"""leanXMSS in Python, used by gen.py to make the EVM test vectors. It is not the specification: that is
formal/Scheme/Spec.lean, which this file follows definition by definition (Lean's signer also stops its search
after 2^32 attempts). `keygen_range` (a key over a range of leaf indices, the subtrees outside it replaced by
surrogate nodes) is the reference signer's pruned key (leanVM's crates/lean_xmss), outside the specification:
the specification's key, over every leaf index, hashes 2^32 one-time keys. `python3 evm/xmss.py` signs and
verifies one message with a key over 2^10 leaf indices, in a few minutes."""

N = 18                  # bytes of a hash value, of the public parameter and of the randomizer
PAD = 32                # an 18-byte value in a hash input is zero-padded to 32 bytes (two 16-byte leanVM cells)
V, W, T = 72, 4, 147    # WOTS+C: V chains of W positions (2-bit digits), digits of sum T
H = 32                  # the height of the tree: 2^32 one-time keys
CACHED = 10             # the secret key keeps the levels of the tree from 10 up; the signer rebuilds the rest
MSG_LEN = 32            # bytes of a message
SIG = 4 + N + V * N + H * N     # leaf index, randomizer, chain values, path: 1,894 bytes
ATTEMPTS = 2**32        # the signer's search stops after this many randomizers
TAG = b"leanXMSS"

# Address types
PRF, CHAIN, LEAF, NODE, PARAMETER, SURROGATE, RANDOMIZER, MESSAGE = 0, 1, 2, 3, 5, 6, 7, 12


# Keccak-f[1600] and Keccak-256 over it (rate 136 bytes, Ethereum's padding)

def tables():
    rc, r, rho, x, y = [], 1, [], 1, 0
    for t in range(24):
        c = 0
        for j in range(7):
            r = ((r << 1) ^ ((r >> 7) * 0x71)) % 256
            if r & 2:
                c ^= 1 << ((1 << j) - 1)
        rc.append(c)                                            # the round constant
        x, y = y, (2 * x + 3 * y) % 5
        rho.append((x + 5 * y, (t + 1) * (t + 2) // 2 % 64))    # where lane t of the cycle goes, and its rotation
    return rc, rho


RC, RHO = tables()
MASK = 2**64 - 1
CHI = [((i + 1) % 5 + i // 5 * 5, (i + 2) % 5 + i // 5 * 5) for i in range(25)]


def keccak_f(s):
    """The permutation, on 25 lanes of 64 bits: lane (x, y) is s[x + 5 y]."""
    for rc in RC:
        c = [s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20] for x in range(5)]
        d = [c[x - 1] ^ (c[x - 4] << 1 | c[x - 4] >> 63) & MASK for x in range(5)]
        s = [s[i] ^ d[i % 5] for i in range(25)]                              # theta
        lane = s[1]
        for to, r in RHO:
            lane, s[to] = s[to], (lane << r | lane >> (64 - r)) & MASK         # rho and pi
        s = [s[i] ^ ~s[j] & s[k] for i, (j, k) in enumerate(CHI)]             # chi
        s[0] ^= rc                                                            # iota
    return s


def keccak256(data):
    data += b"\x01" + bytes(-(len(data) + 1) % 136)
    data = data[:-1] + bytes([data[-1] | 0x80])
    s = [0] * 25
    for at in range(0, len(data), 136):
        for i in range(17):
            s[i] ^= int.from_bytes(data[at + 8 * i:at + 8 * i + 8], "little")
        s = keccak_f(s)
    return b"".join(x.to_bytes(8, "little") for x in s[:4])


# Hashes

def le(width, x):
    return x.to_bytes(width, "little")


def pad(x):
    """An 18-byte value zero-padded to 32 bytes."""
    return x + bytes(PAD - len(x))


def adrs(typ, hi, lo, step=0):
    """The 16-byte address: lo (4 bytes), hi (3), the type plus 32 times the chain step (1), then 8 zero bytes;
    little-endian."""
    return le(4, lo) + le(3, hi) + bytes([typ + 32 * step]) + bytes(8)


def th(P, address, x):
    """The tweakable hash: Keccak-256 of pad(P) || address || x, its first N bytes."""
    return keccak256(pad(P) + address + x)[:N]


def scheme_seed(seed):
    """S, from which every secret derives: Keccak-256 of the tag and the key's seed."""
    return keccak256(TAG + seed)


def parameter(S, first=0, last=2**H - 1):
    """P, under the zero public parameter: the hash of S and the key's first and last leaf index (every leaf
    index for the specification's key)."""
    return th(bytes(N), adrs(PARAMETER, 0, 0), S + le(4, first) + le(4, last))


# WOTS+C: the one-time key at leaf index e

def secret(P, S, e, i):
    """The start of chain i."""
    return th(P, adrs(PRF, i, e), S)


def chain(P, e, i, value, start, stop):
    """Steps start to stop of chain i: the address carries the step, the chain index follows the value."""
    for j in range(start, stop):
        value = th(P, adrs(CHAIN, 0, e, j), pad(value) + le(16, i))
    return value


def leaf(P, e, ends):
    return th(P, adrs(LEAF, 0, e), b"".join(pad(x) for x in ends))


def wots_pk(P, S, e):
    return leaf(P, e, [chain(P, e, i, secret(P, S, e, i), 0, W - 1) for i in range(V)])


def digest(P, e, m, R):
    return keccak256(pad(P) + adrs(MESSAGE, 0, e) + m + pad(R))[:N]


def digits(d):
    """The V digits of a digest, two bits each, little-endian."""
    return [d[i // 4] >> (2 * (i % 4)) & 3 for i in range(V)]


def node(P, z, j, left, right):
    """Node j of level z of the tree, from its two children."""
    return th(P, adrs(NODE, z, j), pad(left) + pad(right))


def climb(P, value, e, path):
    """The root from a leaf and its siblings."""
    for z, sibling in enumerate(path, 1):
        value = node(P, z, e >> z, *((value, sibling) if (e >> (z - 1)) & 1 == 0 else (sibling, value)))
    return value


# Key generation, signing, verification

def merkle(P, first, leaves, height, other=None):
    """The levels 0 to height above `leaves`, the leaves from index `first` on. A node whose subtree holds none
    of them is `other(z, j)` (a pruned key's surrogate); the specification's tree has none."""
    levels = [leaves]
    for z in range(1, height + 1):
        low, base = levels[-1], first >> (z - 1)
        last = (first + len(leaves) - 1) >> z

        def child(j):
            return low[j - base] if 0 <= j - base < len(low) else other(z - 1, j)
        levels.append([node(P, z, j, child(2 * j), child(2 * j + 1)) for j in range(first >> z, last + 1)])
    return levels


def keygen_range(seed, first, last):
    """The reference signer's key over the leaf indices first..last: the subtrees outside are surrogates, hashes
    of S, and P binds the range. Over every leaf index it is the specification's key, which hashes 2^32
    one-time keys."""
    S = scheme_seed(seed)
    P = parameter(S, first, last)
    levels = merkle(P, first, [wots_pk(P, S, e) for e in range(first, last + 1)], H,
                    lambda z, j: th(P, adrs(SURROGATE, z, j), S))
    root = levels[H][0]
    return root + P, (S, P, first, last, levels)


def sign(sk, e, m):
    """The signature of m at leaf index e: the least randomizer whose digest has digits of sum T, the chains
    opened at its digits, the path. Never sign two messages at one leaf index."""
    S, P, first, last, levels = sk
    assert len(m) == MSG_LEN and first <= e <= last
    R0 = int.from_bytes(th(P, adrs(RANDOMIZER, 0, e), S + m), "little")
    c = 0
    while sum(x := digits(digest(P, e, m, R := le(N, (R0 + c) % 2**(8 * N))))) != T:
        c += 1
    assert c < ATTEMPTS
    values = [chain(P, e, i, secret(P, S, e, i), 0, x[i]) for i in range(V)]
    path = [levels[z][((e >> z) ^ 1) - (first >> z)] if 0 <= ((e >> z) ^ 1) - (first >> z) < len(levels[z])
            else th(P, adrs(SURROGATE, z, (e >> z) ^ 1), S) for z in range(H)]
    return le(4, e) + R + b"".join(values) + b"".join(path)


def verify(pk, m, sig):
    if len(pk) != 2 * N or len(m) != MSG_LEN or len(sig) != SIG:
        return False
    root, P = pk[:N], pk[N:]
    e, R = int.from_bytes(sig[:4], "little"), sig[4:4 + N]
    x = digits(digest(P, e, m, R))
    if sum(x) != T:
        return False
    at = 4 + N
    ends = [chain(P, e, i, sig[at + N * i:at + N * (i + 1)], x[i], W - 1) for i in range(V)]
    at += V * N
    path = [sig[at + N * z:at + N * (z + 1)] for z in range(H)]
    return climb(P, leaf(P, e, ends), e, path) == root


if __name__ == "__main__":
    assert keccak256(b"").hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    pk, sk = keygen_range(bytes(32), 1024, 2047)
    m = bytes(range(MSG_LEN))
    sig = sign(sk, 1500, m)
    assert len(sig) == SIG == 1894 and verify(pk, m, sig)
    assert not verify(pk, m[::-1], sig) and not verify(pk, m, sig[:-1] + bytes([sig[-1] ^ 1]))
    print("ok: public key", pk.hex())
