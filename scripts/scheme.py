#!/usr/bin/env python3
"""The cost model of leanXMSS: the size of a signature and what key generation, signing and verification cost,
for the parameters of formal/Scheme/Spec.lean.

    python3 scripts/scheme.py            prints them

The unit of every cost is the Keccak-f permutation: a call of l bytes to Keccak-256 costs floor(l / 136) + 1 of
them. Every hash is a tweakable hash, pad(P) || ADRS || payload, 48 bytes before its payload, except the seed's.

The scheme is stateful: a key signs once at each of its 2^H leaf indices. Key generation hashes all 2^H one-time
keys; a signature grinds its randomizer until the digits of the digest sum to the target (CODEWORD is the chance of
one attempt, exact), opens the chains and rebuilds the 2^CACHED one-time keys under the signed leaf for the lower
levels of its path (the key keeps the levels from CACHED up).
"""

import json
import math
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- the parameters, which formal/Scheme/Spec.lean defines

N = 18            # bytes of a hash value, of the public parameter P and of the randomizer R
BITS = 143        # the security level that formal/Statements/ states
PAD = 32          # an N-byte value in a hash input is zero-padded to 32 bytes
ADRS = 16         # bytes of an address
H = 32            # the height of the tree: 2^H one-time keys, one per leaf index
CACHED = 10       # the key keeps the levels of the tree from CACHED up; a signature rebuilds those below
CHAINS, CHAIN_LENGTH, TARGET_SUM = 72, 4, 147   # WOTS+C: V chains of W positions (2-bit digits), digits of sum T
MESSAGE = 36      # bytes of a message
ATTEMPTS = 2**H   # the signer's search for a randomizer stops after this many
SEED, TAG = 32, 8  # bytes of the key's seed and of the tag hashed before it ("leanXMSS")
# the digits are the first 144 bits of the digest, all of its N bytes
assert CHAINS * (CHAIN_LENGTH.bit_length() - 1) == 8 * N

SIZE = 4 + N + CHAINS * N + H * N   # bytes of a signature: leaf index, randomizer, chain values, path
PUBLIC_KEY = 2 * N                  # root || P
RATE = 136                          # bytes Keccak-256 absorbs per Keccak-f permutation

# ---------------------------------------------------------------- hash calls


def cost(length):
    """Keccak-f permutations of a hash of `length` bytes."""
    return length // RATE + 1


def call(payload):
    """Keccak-f permutations of a tweakable hash: pad(P) || ADRS || payload."""
    return cost(PAD + ADRS + payload)


def n_sum(v, q, s):
    """Number of v-tuples in [0, q - 1] with sum s."""
    poly = [1]
    for _ in range(v):
        new = [0] * (len(poly) + q - 1)
        for i, c in enumerate(poly):
            for d in range(q):
                new[i + d] += c
        poly = new
    return poly[s] if 0 <= s < len(poly) else 0


SCHEME_SEED = cost(TAG + SEED)             # S = Keccak-256(TAG || seed)
PARAMETER = call(PAD + 4 + 4)              # P, from S and the first and last leaf index
SECRET = call(PAD)                         # the start of a chain, from S
STEP = call(PAD + 16)                      # a chain step: the padded value and the chain index on 16 bytes
LEAF = call(CHAINS * PAD)                  # a one-time public key, from its padded chain ends: 18 permutations
NODE = call(2 * PAD)                       # a node, from its two padded children
RANDOMIZER = call(PAD + MESSAGE)           # R0, from S and the message
DIGEST = call(MESSAGE + PAD)               # the digest, from the message and the padded randomizer
assert (SCHEME_SEED, PARAMETER, SECRET, STEP, LEAF, NODE, RANDOMIZER, DIGEST) == (1, 1, 1, 1, 18, 1, 1, 1)

WOTS_KEY = CHAINS * SECRET + CHAINS * (CHAIN_LENGTH - 1) * STEP + LEAF   # one leaf: 306 permutations
WOTS_KEY_CALLS = CHAINS + CHAINS * (CHAIN_LENGTH - 1) + 1
VERIFY_STEPS = CHAINS * (CHAIN_LENGTH - 1) - TARGET_SUM   # the chain steps left to the verifier: 69

CODEWORD = Fraction(n_sum(CHAINS, CHAIN_LENGTH, TARGET_SUM), CHAIN_LENGTH**CHAINS)   # an attempt's digits sum to T
TRIES = 1 / CODEWORD   # the expected attempts of a search that never stops, ~2^16.99
# The expected attempts of the signer's search, which stops after ATTEMPTS: sum over k < ATTEMPTS of (1 - p)^k,
# TRIES less TRIES (1 - p)^ATTEMPTS, a term below 2^-40000: TRIES to every printed digit.
assert ATTEMPTS * -math.log2(1 - float(CODEWORD)) > 40000


def keygen():
    """Permutations of key generation: S and P, the 2^H one-time keys, the 2^H - 1 nodes above them."""
    return SCHEME_SEED + PARAMETER + 2**H * WOTS_KEY + (2**H - 1) * NODE


def keygen_calls():
    """Hash calls of key generation."""
    return 2 + 2**H * WOTS_KEY_CALLS + 2**H - 1


# What a signature costs besides its search: R0, the chains opened at the digits (the starts and T steps), the
# 2^CACHED one-time keys under the signed leaf and the nodes up to the cached level.
SIGN_FIXED = (RANDOMIZER + CHAINS * SECRET + TARGET_SUM * STEP + 2**CACHED * WOTS_KEY + (2**CACHED - 1) * NODE)


def sign_worst():
    """Permutations of a signature whose search runs to its limit: ATTEMPTS digests."""
    return SIGN_FIXED + ATTEMPTS * DIGEST


def sign_expected():
    """Expected permutations of a signature: TRIES digests (see TRIES)."""
    return SIGN_FIXED + TRIES * DIGEST


def search_within(bits):
    """The fewest attempts k with exp(-p k) <= 2^-bits, so (1 - p)^k <= 2^-bits: the search takes more than k attempts
    with probability at most 2^-bits. formal/Statements/SigningCost.lean proves this k (it bounds (1 - p)^k by
    exp(-p k)); the least k with (1 - p)^k <= 2^-144 is 50 smaller. Floating point: k is far from a boundary."""
    return math.ceil(bits * math.log(2) / float(CODEWORD))


def sign_within(bits):
    """Permutations a signature exceeds with probability at most 2^-bits."""
    return SIGN_FIXED + search_within(bits) * DIGEST


VERIFY = DIGEST + VERIFY_STEPS * STEP + LEAF + H * NODE        # 120 permutations, those of an accepting verification
VERIFY_CALLS = 1 + VERIFY_STEPS + 1 + H                        # 103 hash calls

# ---------------------------------------------------------------- the EVM

# verify(bytes32 root, bytes32 P, bytes32 m0, bytes32 m1, bytes sig): selector, root, P, the message as two words,
# offset, length; then the signature, padded to 32 bytes
CALLDATA_HEAD = 4 + 32 + 32 + 32 + 32 + 32 + 32
CALLDATA = CALLDATA_HEAD + -(-SIZE // 32) * 32


def execution_gas():
    """The gas of one verification, called from a contract with the account warm: measured (evm/gas.json, which
    `evm/gen.py --measure` writes), the largest over the test vectors and a sample of signatures."""
    return json.load(open(os.path.join(HERE, "..", "evm", "gas.json")))["execution_gas"]


# ---------------------------------------------------------------- output


def main():
    print(f"leanXMSS: {BITS} bits, hash values of {N} bytes; tree of height {H} (2^{H} signatures), WOTS+C {CHAINS} "
          f"chains of length {CHAIN_LENGTH}, T = {TARGET_SUM} (codeword probability 2^{math.log2(CODEWORD):.3f}, "
          f"{float(TRIES):,.2f} attempts expected)")
    print(f"public key {PUBLIC_KEY} bytes, signature {SIZE:,} bytes; verification {VERIFY} Keccak-f permutations "
          f"in {VERIFY_CALLS} hash calls")
    print(f"key generation {keygen():,} permutations (307 * 2^32 + 1) in {keygen_calls():,} hash calls")
    print(f"signing: {float(sign_expected()):,.0f} expected ({SIGN_FIXED:,} besides the search), at most "
          f"{sign_worst():,} (2^32 + {sign_worst() - 2**32:,}), more than {sign_within(144):,} with probability at most "
          f"2^-144")
    print(f"EVM: calldata {CALLDATA:,} bytes, execution {execution_gas():,} gas (the largest measured on a sample)")


if __name__ == "__main__":
    main()
