#!/usr/bin/env python3
"""The EVM verifier of leanXMSS, its test vectors and its measured gas.

    python3 evm/gen.py                 writes src/LeanXmss.sol and test/LeanXmss.t.sol (needs pycryptodome)
    python3 evm/gen.py --measure       runs `forge test` and writes gas.json

The scheme is xmss.py's: hash values, the public parameter P and the randomizer R of 18 bytes, zero-padded to 32 in
every hash input; one tree of height 32 over WOTS+C one-time keys of 72 chains of length 4 whose digits sum to 147;
messages of 36 bytes, signatures of 1,894 bytes. Every key and signature here is made and checked by xmss.py, run
with pycryptodome's Keccak-256 in place of its pure-Python sponge. The keys are pruned (xmss.keygen_range: the
reference signer's key over a range of leaf indices, the subtrees outside replaced by surrogate nodes): a verifier
does not depend on the range, and the specification's key, over every leaf index, hashes 2^32 one-time keys.

src/LeanXmss.sol is the verifier, `verify(bytes32 root, bytes32 P, bytes32 m0, bytes32 m1, bytes sig)`, in inline
assembly, the parameters as literals and the loops unrolled (`verifier_source` explains its memory and its code). The
public key root || P is two words, each value at the start of its word, whose 14 low bytes must be zero; the message
is two words, m0 its bytes 0 to 31 and m1 its bytes 32 to 35 at the start of its word, whose 28 low bytes must be
zero: a key and a message have one encoding. The signature must be where the ABI encoder puts it, the offset word
0xa0 (it starts at byte 0xc4 of the calldata). A bad signature, one of another length included, gives false; bad
calldata (low bytes of the key or of m1 that are not zero, another offset, an encoding the ABI decoder refuses)
reverts.

    calldata: selector (4) | root (32) | P (32) | m0 (32) | m1 (32) | 0xa0 (32) | 1,894 (32) | signature, zero-padded (1,920)
    signature: leaf index e (4, little-endian) | R (18) | 72 chain values (18 each) | 32 siblings (18 each, bottom first)

test/LeanXmss.t.sol is a Foundry test. It checks valid signatures, of two keys and two messages each (one key over
the leaf indices 0 to 1023, the other over the last 1,024, below 2^32), logs the gas of one verification, and checks
that tampered calls are rejected: a bit of every byte of the signature, every bit of its leaf index, every bit of
the key and of the message (a bit of the low bytes of the key or of m1 reverts), other lengths, another offset, a
call cut short; signatures whose digest has digits of sum one below and one above the target, which only the sum
check rejects; and the valid signature against a key whose root differs in one bit, a bit in each of its bytes (a
signature does not depend on the root: only the comparison with the root rejects it). It also checks the
verifier's sum of the digits against a plain sum, on edge patterns.

The gas of the verifier is that of a call to it from a contract, the account warm (a cold account adds 2,500): it
depends on the signature only through its digits (the target sum fixes the number of chain steps, not the tests
that find them), so `--measure` also runs it on GAS_SAMPLE signatures and keeps the largest, with the least and the
mean (gas.json).
"""

import hashlib
import json
import os
import re
import subprocess
import sys

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "scripts")]
import scheme
import xmss

calls = 0       # the Keccak-256 calls xmss.py has made


def K(data):
    return keccak.new(digest_bits=256, data=data).digest()


def counted(data):
    global calls
    calls += 1
    return K(data)


# xmss.py's sponge, fast: its functions look the name up at every call
xmss.keccak256 = counted

N, V, W, T, H, PAD, SIG = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H, xmss.PAD, xmss.SIG
assert (N, V, W, T, H, xmss.MSG_LEN, SIG) == (scheme.N, scheme.CHAINS, scheme.CHAIN_LENGTH, scheme.TARGET_SUM,
                                               scheme.H, scheme.MESSAGE, scheme.SIZE)
DB = W.bit_length() - 1             # bits of a digit
PER = 8 // DB                       # digits per byte
assert W == 1 << DB and V * DB == 8 * N and PAD == 32 and 32 < xmss.MSG_LEN <= 64
TAIL = xmss.MSG_LEN - 32           # 4: the bytes of the message in m1

SIG_AT = scheme.CALLDATA_HEAD       # 0xc4: the signature in the calldata, where the ABI encoder puts it
MASK = ((1 << 8 * N) - 1) << (256 - 8 * N)          # the 18 bytes of a value at the start of its word


def ones(lane, count, at=0):
    """`count` ones, one at the bottom of each lane of `lane` bits, from bit `at` up."""
    return sum(1 << (at + lane * i) for i in range(count))


def digit_sum():
    """The sum of the V digits of DB bits, the first 8 N bytes of the word `d`, in lanes: the Yul statements that
    set `x`, the Yul expression of the sum, and the same computation in Python, over 256-bit words.

    No lane carries, for any word. A first fold adds the two digits of each lane of 4 bits, at most 6 < 2^4; a
    second adds the two 4-bit lanes of each byte (four digits), at most 12 < 2^8. Both keep only the first 8 N bytes
    (their masks are zero below). The product by the sum of 2^(8 j), j < N, holds in its byte k the sum of the
    bytes k to k + N - 1 below it in the word, at most 18 x 12 = 216 < 2^8, so no partial sum reaches the byte above,
    and its top byte, the sum of all the bytes of the code, is the sum of the digits; the product is taken mod 2^256,
    which drops only bits above it, so `shr(248, ...)` reads it whole."""
    assert DB == 2 and N * 4 * (W - 1) < 256
    m2, m4, one, low = ones(8, N, 256 - 8 * N) * 0x33, ones(8, N, 256 - 8 * N) * 0x0f, ones(8, N), 256 - 8 * N
    fold = ["let x := add(and(d, 0x%064x), and(shr(2, d), 0x%064x))" % (m2, m2),
            "x := add(and(x, 0x%064x), and(shr(4, x), 0x%064x))" % (m4, m4)]

    def py(d):
        word = (1 << 256) - 1
        x = ((d & m2) + ((d >> 2) & m2)) & word
        x = ((x & m4) + ((x >> 4) & m4)) & word
        return ((x * one) & word) >> 248
    return fold, "shr(248, mul(x, %#x))" % one, py


def plain_sum(d):
    """The sum of the digits of the first 8 N bytes of `d`, one by one, as xmss.digits reads them."""
    return sum(xmss.digits(d.to_bytes(32, "big")[:N]))


def digit_patterns():
    """Words to check the sum of the digits on: for each byte of the code, its 256 values, the other digits all 0,
    all 3, alternately 3 and 0, or those of a hash, the bits past the code all 0 or all 1; and words of hashes."""
    tail = (1 << (256 - 8 * N)) - 1
    code = ~tail & ((1 << 256) - 1)
    bases = [0, code, ones(4, 64) * 3 & code] + [int.from_bytes(K(bytes([i])), "big") for i in range(2)]
    for base in bases:
        for word in (base & code, (base & code) | tail):
            for at in range(248, 248 - 8 * N, -8):          # the byte at bit `at`
                for x in range(256):
                    yield (word & ~(255 << at)) | (x << at)
    for i in range(4096):
        yield int.from_bytes(K(b"digits" + i.to_bytes(4, "big")), "big")


def places():
    """The Yul expression of Q from `le` (le4(e) at the top of a word) and the same in Python: byte k of Q, from
    the top, is 0x30 + 0x20 (bit k of e), the place of the value at level k + 1 of the path. x, the 4 bytes of `le`
    as a number, has byte g of e at bits 24 - 8g; one multiplication puts copies of x 56 bits apart and the mask keeps
    byte g in the low byte of region g, the bits 192 - 64g to 255 - 64g; a second fills the region with it (no
    region overflows); the mask 0x0102040810204080 keeps in its byte j, from the bottom, bit 7 - j of byte g, which
    is bit 8g + 7 - j = k of e; adding 0x7f to each byte (no carry) moves it to the byte's top bit, the shift by 2
    to 0x20, which is added to 0x30 (no carry)."""
    word = (1 << 256) - 1
    spread, regions = sum(1 << (168 - 56 * g) for g in range(4)), sum(0xff << (192 - 64 * g) for g in range(4))
    fill, select = 0x0101010101010101, int("0102040810204080" * 4, 16)
    b7f, b80, b30 = int("7f" * 32, 16), int("80" * 32, 16), int("30" * 32, 16)
    expr = ("add(shr(2, and(add(and(mul(and(mul(shr(224, le), %#x), %#x), %#x), %#x), %#x), %#x)), %#x)"
            % (spread, regions, fill, select, b7f, b80, b30))

    def py(le):
        x = (((le >> 224) * spread) & word & regions) * fill & word & select
        return (((x + b7f) & word & b80) >> 2) + b30
    return expr, py


def halve():
    """The Yul expression of le4(x >> 1) from `l`, le4(x) at the top of a word, and the same in Python: each byte
    shifted down by one, its top bit taken from the bottom bit of the byte after it (the next more significant)."""
    m7f, m80 = 0x7f7f7f7f << 224, 0x80808080 << 224
    word = (1 << 256) - 1
    return ("or(and(shr(1, l), %#x), and(shl(15, l), %#x))" % (m7f, m80),
            lambda l: ((l >> 1) & m7f) | ((l << 15) & word & m80))


def verifier_source():
    """The Solidity source of the verifier: inline assembly, loops unrolled.

    Memory: every hash input is pad(P) | ADRS | payload, so P (the word of the calldata, its low bytes zero) stays
    at 0x00, the 16-byte address at 0x20 and the payload from 0x30, in words: a chain step hashes P, its address,
    the value at 0x30 and the chain index at 0x50 (16 bytes, the index in the first), 0x60 bytes; a node two words,
    at 0x30 and 0x50, 0x70 bytes; a one-time key its 72 chain ends, at 0x30 + 32 i, 0x930 bytes; the digest the
    36-byte message, m0 at 0x30 and m1 at 0x50, and R after it, at 0x54, 0x74 bytes.

    A value of 18 bytes is padded with 14 zero bytes. A hash is masked to its 18 bytes and stored as a word; a value
    of the calldata (R, a chain value, a sibling) is copied, 18 bytes, to a place whose padding is already zero:
    memory not written before, or the words at 0x30 and 0x50, whose bytes 18 to 31 are written only by masked words
    and by `mstore(0x40, 0)` (the address, a word at 0x20, writes zeros at 0x30 to 0x3f). An address is written
    before the payload's first word, which writes over the 16 bytes after it; the step of a chain, the only byte of
    its address that changes, by `mstore8` at 0x27. Its fields are le4(lo) at the top 4 bytes, le3(hi) (here the
    level of a node, or 0) at bits 200 to 223, the type plus 32 times the step at bits 192 to 199. `le`, le4(e) at
    the top of a word, is the first word of the signature masked to its 4 bytes.

    The digest: P, the address (MESSAGE, e), m0 at 0x30, m1 at 0x50, R at 0x54. The padding of R is the 28 low
    bytes of m1 after it, zero, and 4 bytes not written before. (R at 0x54 to 0x65 is left after the digest; a chain
    step reads up to 0x5f, which `mstore(0x40, 0)` clears, and the end of chain 1, a masked word at 0x50, writes
    over the rest before the one-time key and the path read it.) Its digits are the first 144 bits of the
    Keccak-256 output, 4 per byte, little-endian in the byte; their sum is taken in lanes over the whole code
    (`digit_sum`), which the test checks against a plain sum.

    The chains: the address (CHAIN, e) is written once and the bytes 0x40 to 0x5f cleared, so the index of a chain
    is one `mstore8` at 0x50. The digit of chain i is two bits of the digest, tested one at a time with a constant,
    in words where a set bit sends the test to its `if` or `default` (solc jumps to the code a test selects when its
    value is not zero, after an `iszero` when the code is a `case 0`): n3 = ~(d & (d >> 1)) has the low bit of a
    digit clear iff the digit is 3 (the commonest, 44%), whose chain copies its value as its end after one test;
    another chain copies its value to 0x30, tests the high bit of the digit in nd = ~d (a digit of 0 or 1 runs the
    step 1, the test of the low bit before it the step 0), and runs the last step, 2, which gives the end: 1.85 tests
    per chain on average, the digits weighted by their law in a codeword. The ends are stored at 0x30 + 32 i, the
    input of the one-time key; those of chains 0 and 1 fall on the payload of a chain step, so they are computed
    last, kept on the stack and stored after the chains, with the address (LEAF, e) at 0x20.

    The path: at level z (1 to 32) the value goes to 0x30 or 0x50, byte z - 1 of Q (`places`: 0x30 + 0x20 times
    bit z - 1 of e), and the sibling to the other place (the place xor 0x60); the address (NODE, z, e >> z) is
    le4(e >> z) at the top of a word, or-ed with the constant of the level. le4(e >> (8k + r)) is le4(e >> r) shifted
    left k bytes: the eight le4(e >> r) (`halve`, from le) are stored as words at TABLES + 64 r, over the ends of the
    one-time key, which are no longer needed, so that `mload(TABLES + 64 r + k)` reads it, its low bytes zero: the 3
    bytes after each word, which k up to 3 reads, are padding of an end, zero.

    The 14 low bytes of root and P and the 28 low bytes of m1 must be zero, else the call reverts: the computed
    root, masked, is compared with the whole word root, P is hashed as it is, its low bytes as its padding, and m1
    as it is, its low bytes as the padding of R."""
    MSG, CHAIN, LEAF, NODE = xmss.MESSAGE, xmss.CHAIN, xmss.LEAF, xmss.NODE
    VALUE, SECOND, STEP, PAIR = 0x30, 0x50, 0x60, 0x70      # the payload's words; the bytes of a step, of a node
    RAND, DIGEST = SECOND + TAIL, SECOND + TAIL + PAD       # R in the digest's input; the bytes of the digest
    END = lambda i: VALUE + 32 * i                          # the end of chain i in the one-time key's input
    LEAF_LEN = END(V)
    TABLES = END(2) + N                                     # le4(e >> r) at TABLES + 64 r, r < 8
    assert END(2) >= PAIR and LEAF_LEN == PAD + 16 + PAD * V and W == 4 and PER == 4
    assert DIGEST == PAD + 16 + xmss.MSG_LEN + PAD and RAND + N <= PAIR    # R in the word at 0x50, its padding after
    for r in range(8):                                      # the 3 bytes after each table are padding of an end
        assert all(N <= (TABLES + 64 * r + 32 + t - VALUE) % 32 for t in range(3)) and TABLES + 64 * r + 35 <= LEAF_LEN
    assert max(CHAIN + 32 * (W - 2), LEAF, NODE, MSG) < 256 and H == 32 and V <= 256
    at_r, at_v, at_path = SIG_AT + 4, SIG_AT + 4 + N, SIG_AT + 4 + N + N * V
    assert at_path + N * H == SIG_AT + SIG
    fail = "{ mstore(0, 0) return(0, 32) }"

    def hashed(length):
        return "and(keccak256(0, %#x), %#x)" % (length, MASK)

    def step(j):
        return "mstore8(0x27, %d) mstore(%#x, %s)" % (CHAIN + 32 * j, VALUE, hashed(STEP))

    def chain_code(i, store, copy):
        """Chain i; `store(expr)` stores its end, `copy` stores its value as its end."""
        low = 1 << (256 - 8 * (i // PER + 1) + DB * (i % PER))     # the low bit of digit i in the digest
        return f"""            switch and(n3, {low:#x})
            case 0 {{ {copy} }}
            default {{
                mstore8({SECOND:#x}, {i})
                calldatacopy({VALUE:#x}, {at_v + N * i:#x}, {N})
                if and(nd, {low << 1:#x}) {{
                    if and(nd, {low:#x}) {{ {step(0)} }}
                    {step(1)}
                }}
                mstore8(0x27, {CHAIN + 32 * (W - 2)}) {store(hashed(STEP))}
            }}
"""

    chains = "".join(chain_code(i, lambda x, i=i: "mstore(%#x, %s)" % (END(i), x),
                                "calldatacopy(%#x, %#x, %d)" % (END(i), at_v + N * i, N)) for i in range(2, V))
    for i in (1, 0):
        chains += chain_code(i, lambda x, i=i: "end%d := %s" % (i, x),
                             "end%d := and(calldataload(%#x), %#x)" % (i, at_v + N * i, MASK))

    fold, total, py = digit_sum()
    fold = ("\n" + " " * 16).join(fold)
    assert all(py(x) == plain_sum(x) for x in digit_patterns())

    q_expr, q_py = places()
    half, half_py = halve()
    samples = (0, 1, 677, 0x12345678, 0x9abcdef0, 2**31 + 5, 2**32 - 1, 2**32 - 1024 + 345)
    for e in samples:
        le = int.from_bytes(xmss.le(4, e), "big") << 224
        assert all((q_py(le) >> (248 - 8 * k)) & 255 == VALUE + (SECOND - VALUE) * (e >> k & 1) for k in range(H))
        l = le
        for r in range(8):
            assert l == int.from_bytes(xmss.le(4, e >> r), "big") << 224
            l = half_py(l)
    tables = "".join(f"""            l := {half}
            mstore({TABLES + 64 * r:#x}, l)
""" for r in range(1, 8))

    levels = ""
    for z in range(1, H + 1):
        k, r = divmod(z, 8)
        level = (z << 216) | (NODE << 192)
        for e in samples:           # the address the level writes, the table read as the verifier reads it
            table = (int.from_bytes(xmss.le(4, e >> r), "big") << (224 + 8 * k)) & ((1 << 256) - 1)
            assert (table | level).to_bytes(32, "big")[:16] == xmss.adrs(NODE, z, e >> z)
        address = "%#x" % level if z == H else "or(mload(%#x), %#x)" % (TABLES + 64 * r + k, level)
        levels += f"""            {{
                let b := byte({z - 1}, Q)
                mstore(0x20, {address})
                mstore(b, h)
                calldatacopy(xor(b, {VALUE ^ SECOND:#x}), {at_path + N * (z - 1):#x}, {N})
                h := {hashed(PAIR)}
            }}
"""

    def address(typ):
        return "or(le, %#x)" % (typ << 192)
    assert int.from_bytes(xmss.adrs(MSG, 0, 0), "big") << 128 == MSG << 192
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanXMSS: {scheme.BITS} bits (hash values of {N} bytes), a tree of height {H}; WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity ^0.8.24;

/// Verifies a {SIG}-byte signature of the {xmss.MSG_LEN}-byte message m0 || m1[0:{TAIL}]. `root` and `P` are the halves of
/// the public key, {N} bytes each, at the start of their words: the {32 - N} bytes after them must be zero, or the
/// call reverts; so must the {32 - TAIL} bytes of `m1` after the message. The signature must be at the place the ABI
/// encoder gives it, the offset word {SIG_AT - 4 - 32:#x}, or the call reverts.
contract LeanXmss {{
    function verify(bytes32 root, bytes32 P, bytes32 m0, bytes32 m1, bytes calldata sig) external pure returns (bool) {{
        assembly {{
            // Memory: P at 0x00, the address at 0x20, the payload from 0x30 in words of 32 bytes (see evm/gen.py).
            // The block uses memory from 0 without allocating, free-memory pointer included, and always ends in
            // `return`: not to be inlined.
            if or(or(shl({8 * N}, root), shl({8 * N}, P)), shl({8 * TAIL}, m1)) {{ revert(0, 0) }}
            if iszero(eq(sig.offset, {SIG_AT:#x})) {{ revert(0, 0) }}
            if iszero(eq(sig.length, {SIG})) {fail}
            let le := and(calldataload({SIG_AT:#x}), {0xffffffff << 224:#x})
            // the digest: P | ADRS(MESSAGE, e) | m0 | m1[0:{TAIL}] | R
            mstore(0x00, P)
            mstore(0x20, {address(MSG)})
            mstore({VALUE:#x}, m0)
            mstore({SECOND:#x}, m1)
            calldatacopy({RAND:#x}, {at_r:#x}, {N})
            let d := keccak256(0, {DIGEST:#x})
            {{
                {fold}
                if iszero(eq({total}, {T})) {fail}
            }}
            // the chains: P | ADRS(CHAIN, e, step) | value | le16(i); the ends at {END(0):#x} + 32 i
            mstore(0x20, le)
            mstore(0x40, 0)
            let n3 := not(and(d, shr(1, d)))
            let nd := not(d)
            let end0, end1
{chains}            // the one-time key: P | ADRS(LEAF, e) | the {V} ends
            mstore(0x20, {address(LEAF)})
            mstore({END(0):#x}, end0)
            mstore({END(1):#x}, end1)
            let h := {hashed(LEAF_LEN)}
            // the path: P | ADRS(NODE, z, e >> z) | left | right
            let Q := {q_expr}
            {{
                let l := le
                mstore({TABLES:#x}, l)
{tables}            }}
{levels}            mstore(0, eq(h, root))
            return(0, 32)
        }}
    }}
}}
"""


# Solidity, in a test contract whose verifier is `v`: a call to it, its answer and its gas.
RUN = """    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {
        address a = address(v);
        uint256 g = gasleft();
        assembly {
            let success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            ok := and(success, mload(0))
        }
        used = g - gasleft();
    }
"""


def test_source(vectors, rejected):
    """The test of the verifier. `vectors` (accepted) and `rejected`: (label, pk, m, signature), pk being root || P
    and m 36 bytes."""
    at_len = SIG_AT - 32                        # the length word of the signature in the calldata

    def words(pk, m):                           # root, P, m0, m1: each at the start of its word
        return ", ".join("0x" + x.ljust(32, bytes(1)).hex() for x in (pk[:N], pk[N:], m[:32], m[32:]))
    cases = ""
    for label, pk, m, sig in vectors:
        cases += f"""
    function test_{label}() public {{
        check("{label}", {words(pk, m)},
            hex"{sig.hex()}");
    }}
"""
    for label, pk, m, sig in rejected:
        cases += f"""
    function test_{label}() public view {{
        refused(abi.encodeCall(v.verify, ({words(pk, m)},
            hex"{sig.hex()}")), "{label}: accepted");
    }}
"""
    fold, total, _ = digit_sum()
    fold = ("\n" + " " * 12).join(fold)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity ^0.8.24;

import {{LeanXmss}} from "../src/LeanXmss.sol";

contract LeanXmssTest {{
    event log_named_uint(string key, uint256 val);

    LeanXmss v = new LeanXmss();

{RUN}
    /// The call returns false: it neither returns true nor reverts.
    function refused(bytes memory cd, string memory what) internal view {{
        address a = address(v);
        bool success;
        uint256 size;
        uint256 value;
        assembly {{
            mstore(0, 1)
            success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            value := mload(0)
        }}
        require(success, string.concat(what, " (the call reverts)"));
        require(size == 32 && value == 0, what);
    }}

    /// The call reverts.
    function reverts(bytes memory cd, string memory what) internal view {{
        (bool success,) = address(v).staticcall(cd);
        require(!success, what);
    }}

    /// The call with one bit of its calldata flipped (byte `at`, bit `bit`) is rejected: it reverts if `revert`,
    /// else it returns false.
    function flipped(bytes memory cd, uint256 at, uint256 bit, bool revert_) internal view {{
        cd[at] ^= bytes1(uint8(1 << bit));
        if (revert_) reverts(cd, "a call with a low byte of the key or of m1 set does not revert");
        else refused(cd, "a tampered call is accepted");
        cd[at] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, bytes32 root, bytes32 P, bytes32 m0, bytes32 m1, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, (root, P, m0, m1, sig));
        (bool ok,) = run(cd);                      // warms the account
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(cd);
        require(ok);
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
        // the calldata: selector, root at 4, P at 36, m0 at 68, m1 at 100, offset at 132, length at {at_len}, the
        // signature at {SIG_AT}
        // every bit of root, P, m0 and m1: of the {N} bytes of root and P, of m0 and of the {TAIL} bytes of m1, false;
        // of the {32 - N} low bytes of root and P and the {32 - TAIL} of m1, a revert
        for (uint256 i = 0; i < 1024; i++)
            flipped(cd, 4 + i / 8, i % 8, (i < 512 && (i / 8) % 32 >= {N}) || (i >= 768 && (i / 8) % 32 >= {TAIL}));
        reverts(abi.encodeCall(v.verify, (root | bytes32(uint256(type(uint{8 * (32 - N)}).max)), P, m0, m1, sig)),
            "a root with its low bytes set does not revert");
        reverts(abi.encodeCall(v.verify, (root, P | bytes32(uint256(type(uint{8 * (32 - N)}).max)), m0, m1, sig)),
            "a P with its low bytes set does not revert");
        reverts(abi.encodeCall(v.verify, (root, P, m0, m1 | bytes32(uint256(type(uint{8 * (32 - TAIL)}).max)), sig)),
            "an m1 with its low bytes set does not revert");
        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {SIG_AT} + i, i % 8, false);     // a bit of every byte
        for (uint256 i = 0; i < 32; i++) flipped(cd, {SIG_AT} + i / 8, i % 8, false);        // every bit of the leaf index
        (ok,) = run(cd);
        require(ok);
        // other lengths, the bytes of the call left as they are: the length word alone, one less and one more
        uint256 len = sig.length;
        assembly {{
            mstore(add(cd, {at_len + 32}), sub(len, 1))
        }}
        refused(cd, "a signature declared one byte shorter is accepted");
        assembly {{
            mstore(add(cd, {at_len + 32}), add(len, 1))
        }}
        refused(cd, "a signature declared one byte longer is accepted");
        assembly {{
            mstore(add(cd, {at_len + 32}), len)
        }}
        // the call cut short: the ABI decoder reverts
        uint256 size = cd.length;
        assembly {{
            mstore(cd, sub(size, 32))
        }}
        reverts(cd, "a call cut short does not revert");
        assembly {{
            mstore(cd, size)
        }}
        (ok,) = run(cd);
        require(ok);
        // the signature at another offset, a word after its place: valid ABI, but not the verifier's
        reverts(abi.encodePacked(v.verify.selector, root, P, m0, m1, uint256({SIG_AT - 4:#x}), uint256(0), len, sig),
            "a signature at another offset does not revert");
        // and re-encoded: one byte more, one byte less
        refused(abi.encodeCall(v.verify, (root, P, m0, m1, bytes.concat(sig, hex"00"))), "a longer signature is accepted");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (root, P, m0, m1, sig)), "a shorter signature is accepted");
    }}
{cases}
    /// The sum of the digits as the verifier takes it (evm/gen.py: digit_sum).
    function lanes(uint256 d) internal pure returns (uint256 total) {{
        assembly {{
            {fold}
            total := {total}
        }}
    }}

    /// The sum of the {V} digits of {DB} bits, the first {N} bytes of the word, {PER} per byte, one by one.
    function plain(uint256 d) internal pure returns (uint256 total) {{
        for (uint256 i = 0; i < {V}; i++) total += (d >> (256 - 8 * (i / {PER} + 1) + {DB} * (i % {PER}))) & {W - 1};
    }}

    /// For each byte of the code, its 256 values, the other digits all 0, all {W - 1}, alternately {W - 1} and 0, or those
    /// of two hashes, the {256 - 8 * N} bits past the code all 0 or all 1; and 4,096 words of hashes.
    function test_digit_sum() public pure {{
        uint256 code = ((uint256(1) << {8 * N}) - 1) << {256 - 8 * N};
        uint256 alternate;
        for (uint256 i = 0; i < 256; i += 4) alternate |= uint256(3) << i;
        uint256[5] memory bases = [uint256(0), code, alternate, uint256(keccak256("base0")), uint256(keccak256("base1"))];
        for (uint256 b = 0; b < bases.length; b++) {{
            for (uint256 tail = 0; tail < 2; tail++) {{
                uint256 word = (bases[b] & code) | (tail == 0 ? 0 : (uint256(1) << {256 - 8 * N}) - 1);
                for (uint256 k = 0; k < {N}; k++) {{
                    uint256 at = 256 - 8 * (k + 1);
                    uint256 cleared = word & ~(uint256(255) << at);
                    for (uint256 x = 0; x < 256; x++) {{
                        uint256 w = cleared | (x << at);
                        require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
                    }}
                }}
            }}
        }}
        for (uint256 i = 0; i < 4096; i++) {{
            uint256 w = uint256(keccak256(abi.encode(i)));
            require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
        }}
    }}
}}
"""


def message(tag, j):
    """Message `j` (bytes) of the series `tag`: the 36 first bytes of two hashes."""
    return (K(tag + j) + K(tag + j + b"+"))[:xmss.MSG_LEN]


# The two keys of the vectors: their seeds, their ranges of leaf indices and the leaf indices they sign at.
KEYS = [(bytes([9]) * 32, 0, 1023, (0, 677)),
        (bytes([7]) * 32, 2**H - 1024, 2**H - 1, (2**H - 1, 2**H - 1024 + 345))]


def sources():
    """Signs the vectors: the sources of the verifier and of its test."""
    # Accepted: signatures of two keys, two messages each.
    vectors = []
    for key, (seed, first, last, indices) in enumerate(KEYS):
        pk, sk = xmss.keygen_range(seed, first, last)
        for j, e in zip((2 * key, 2 * key + 1), indices):
            m = message(b"message", bytes([j]))
            sig = xmss.sign(sk, e, m)
            before = calls
            assert xmss.verify(pk, m, sig) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_key%d_%d" % (key, j), pk, m, sig))

    # Rejected: of the second key and its last message.
    S, P, first, last, levels = sk
    root = pk[:N]
    rejected = []
    # Digits of a sum next to the target (one above is the direction of a forgery), which only the sum check
    # rejects: the valid signature with another randomizer, whose digest has digits of that sum, and its chains
    # opened at them; without the sum check they would verify.
    R0 = int.from_bytes(xmss.th(P, xmss.adrs(xmss.RANDOMIZER, 0, e), S + m), "little")
    at_v, at_path = 4 + N, 4 + N + V * N
    for name, total in (("below", T - 1), ("above", T + 1)):
        c = 0
        while sum(x := xmss.digits(xmss.digest(P, e, m, R := xmss.le(N, (R0 + c) % 2**(8 * N))))) != total:
            c += 1
        values = [xmss.chain(P, e, i, xmss.secret(P, S, e, i), 0, x[i]) for i in range(V)]
        off_sum = sig[:4] + R + b"".join(values) + sig[at_path:]
        assert len(off_sum) == SIG and not xmss.verify(pk, m, off_sum)
        ends = [xmss.chain(P, e, i, values[i], x[i], W - 1) for i in range(V)]
        path = [off_sum[at_path + N * z:at_path + N * (z + 1)] for z in range(H)]
        assert xmss.climb(P, xmss.leaf(P, e, ends), e, path) == root
        rejected.append(("python_sum_" + name, pk, m, off_sum))
    # The key with its root one bit away, with the valid signature: a bit in every byte of the root, and its last.
    for bit in sorted({8 * byte + byte % 8 for byte in range(N)} | {8 * N - 1}):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        assert not xmss.verify(other + P, m, sig)
        rejected.append(("python_root_bit%d" % bit, other + P, m, sig))

    return verifier_source(), test_source(vectors, rejected)


def write():
    """Writes the sources of the verifier and of its test."""
    verifier, test = sources()
    for path, text in ((("src", "LeanXmss.sol"), verifier), (("test", "LeanXmss.t.sol"), test)):
        open(os.path.join(HERE, *path), "w").write(text)
        print("written:", os.path.join("evm", *path))


GAS_SAMPLE = 1024       # signatures the gas is measured on: 8 keys of 128 leaf indices, each signed once
SAMPLE_TEST = """// SPDX-License-Identifier: MIT OR Apache-2.0
// Written and removed by evm/gen.py --measure: the gas of the verifier on the calls of cache/gas_sample.bin.
pragma solidity ^0.8.24;

import {LeanXmss} from "../src/LeanXmss.sol";

interface Vm {
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract GasSampleTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    LeanXmss v = new LeanXmss();

RUN
    function test_sample() public {
        bytes memory all = vm.readFileBinary("cache/gas_sample.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 at = 0; at < all.length; at += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), at), SIZE)
            }
            (bool ok,) = run(cd);                      // warms the account
            require(ok, "a valid signature is rejected");
            uint256 used;
            (ok, used) = run(cd);
            require(ok);
            emit log_named_uint("sample: execution gas (call, warm)", used);
        }
    }
}
"""


def sample_calls(job):
    """The calls verify(root, P, m0, m1, sig) of the signatures at the leaf indices `indices` of the key of seed `seed`
    over first..last, ABI-encoded."""
    seed, first, last, indices = job
    pk, sk = xmss.keygen_range(seed, first, last)
    selector, out = K(b"verify(bytes32,bytes32,bytes32,bytes32,bytes)")[:4], b""
    word = lambda x: x.ljust(32, bytes(1))
    for e in indices:
        m = message(b"gas", e.to_bytes(4, "big"))
        sig = xmss.sign(sk, e, m)
        assert xmss.verify(pk, m, sig)
        out += (selector + word(pk[:N]) + word(pk[N:]) + m[:32] + word(m[32:]) + (SIG_AT - 36).to_bytes(32, "big")
                + len(sig).to_bytes(32, "big")
                + sig.ljust(-(-len(sig) // 32) * 32, bytes(1)))
    return out


def measure_sample(forge, calldata):
    """The gas of the verifier on GAS_SAMPLE signatures, of 8 keys, each over 128 leaf indices spread over the tree:
    (least, mean, largest)."""
    import multiprocessing
    per, chunk = GAS_SAMPLE // 8, 32
    jobs = []
    for k in range(8):
        first = k * 2**(H - 3) + 1000 * k
        last = first + per - 1
        jobs += [(bytes([32 + k]) * 32, first, last, range(at, at + chunk)) for at in range(first, last + 1, chunk)]
    with multiprocessing.Pool() as pool:
        sample = b"".join(pool.map(sample_calls, jobs))
    assert len(sample) == GAS_SAMPLE * calldata
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    data, test = os.path.join(HERE, "cache", "gas_sample.bin"), os.path.join(HERE, "test", "GasSample.t.sol")
    try:
        open(data, "wb").write(sample)
        open(test, "w").write(SAMPLE_TEST.replace("RUN", RUN).replace("SIZE", str(calldata)))
        run = subprocess.run([forge, "test", "-vv", "--match-path", "test/GasSample.t.sol"], cwd=HERE, capture_output=True, text=True)
    finally:
        for path in (data, test):
            if os.path.exists(path):
                os.remove(path)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    gas = [int(x) for x in re.findall(r"sample: execution gas \(call, warm\): (\d+)", run.stdout)]
    assert len(gas) == GAS_SAMPLE, len(gas)
    return min(gas), round(sum(gas) / len(gas)), max(gas)


def file_sha256(*path):
    return hashlib.sha256(open(os.path.join(HERE, *path), "rb").read()).hexdigest()


def measure():
    """Runs the tests of the verifier and writes gas.json: the verifier's parameters and the gas of a call to it,
    the largest over the test vectors and GAS_SAMPLE more signatures."""
    forge = os.environ.get("FORGE", "forge")
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    run = subprocess.run([forge, "test", "-vv", "--match-path", "test/LeanXmss.t.sol"], cwd=HERE, capture_output=True, text=True)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    solc = re.search(r'^solc *= *"(.*)"', open(os.path.join(HERE, "foundry.toml")).read(), re.M).group(1)
    log = {key: [int(x) for x in re.findall(r"\w+: %s: (\d+)" % re.escape(key), run.stdout)]
           for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)")}
    gas = log["execution gas (call, warm)"]             # one per accepted vector
    assert len(gas) >= 3 and set(log["signature bytes"]) == {SIG} and set(log["calldata bytes"]) == {scheme.CALLDATA}, log
    least, mean, largest = measure_sample(forge, scheme.CALLDATA)
    out = dict(forge=version, solc=solc, verifier="LeanXmss", n=N, height=H, wots=[V, W, T],
               signature_bytes=SIG, calldata_bytes=scheme.CALLDATA, hash_calls=scheme.VERIFY_CALLS,
               permutations=scheme.VERIFY, execution_gas=max(gas + [largest]), execution_gas_of_each_vector=gas,
               execution_gas_sample=dict(signatures=GAS_SAMPLE, least=least, mean=mean, largest=largest),
               verifier_sha256=file_sha256("src", "LeanXmss.sol"), test_sha256=file_sha256("test", "LeanXmss.t.sol"),
               calldata_zero_bytes_of_each_vector=log["calldata zero bytes"])
    print(f"LeanXmss: {out['execution_gas']} gas, the largest measured (vectors {' '.join(map(str, gas))}; {GAS_SAMPLE} signatures: {least} to {largest}, mean {mean}), {SIG} bytes, {scheme.VERIFY_CALLS} hash calls")
    open(os.path.join(HERE, "gas.json"), "w").write(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    measure() if sys.argv[1:] == ["--measure"] else write() if not sys.argv[1:] else print(__doc__)
