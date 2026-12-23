#!/usr/bin/env python3
"""Regenerate the runner fixtures in Tests/ from upstream's Python reference signer (`evm/xmss.py`,
through `pyxmss`, which only swaps in faster sponges). No Lean code computes an expected value.

    python3 scripts/make_fixtures.py verification   Tests/VerificationCorpus.jsonl
    python3 scripts/make_fixtures.py signing        Tests/SigningCorpus.jsonl
    python3 scripts/make_fixtures.py searches       Tests/SigningSearches.jsonl
    python3 scripts/make_fixtures.py retained       Tests/RetainedLevels.jsonl
    python3 scripts/make_fixtures.py all

`verification` keeps the hash cases of the existing corpus and recomputes their outputs, adds the
vectors of Tests/Spec.lean with the tampered variants that file checks, signs with keys at the
lowest and the highest leaf indices and adds tampered variants. `signing` signs with a key pruned to
2^10 leaf indices and generates keys at b = 0 and 3. `searches` places bounded signing and
randomizer searches around the first successful counters: an exact limit, one attempt short of it,
a start on the success, wrap-around modulo 2^160 and the carry out of the randomizer's low 16 bits.
`retained` generates a key at b = 11, whose level 10 holds two kept nodes. Every expected answer
comes from xmss.py.
"""

import argparse
import hashlib
import json
import re
from pathlib import Path

from pyxmss import H, MSG_LEN, N, SIG, T, V, runner_key, xmss

FORMAL = Path(__file__).resolve().parents[1]
TESTS = FORMAL / "Tests"
SEED = bytes(0x80 + i for i in range(32))          # the seed of Tests/Spec.lean
MESSAGE = bytes(0x21 + i for i in range(MSG_LEN))  # the message of Tests/Spec.lean


def line(request, expected):
    return json.dumps({"request": request, "expected": expected}, separators=(",", ":"))


def flip(data, index, bit=0):
    out = bytearray(data)
    out[index] ^= 1 << bit
    return bytes(out)


# Searches. These mirror Gen.randomizerTries with an explicit base, limit and start.

def randomizer_tries(P, root, e, m, base, limit, start):
    for tried in range(1, limit + 1):
        R = ((base + start + tried - 1) % 2 ** (8 * N)).to_bytes(N, "big")
        digits = xmss.digits(P, root, e, m, R)
        if sum(digits) == T:
            return {"randomizer": R.hex(), "digits": digits}, tried
    return None, limit


def base_of(sk, e, m):
    _, P, prf, _, _, _, _, _ = sk
    return int.from_bytes(xmss.keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")


def successes(test, start, count, bound):
    found, value = [], start
    while len(found) < count:
        if value - start > bound:
            raise SystemExit("no success within the search bound")
        if test(value):
            found.append(value)
        value += 1
    return found


def signed(sk, e, m, limit):
    """Gen.signTriesWith at `limit` for a 40-byte message and a leaf index the key holds: the
    signature and the attempts the search used."""
    found, tries = randomizer_tries(sk[1], sk[3], e, m, base_of(sk, e, m), limit, 0)
    if found is None:
        return None, tries
    sig = xmss.sign(sk, e, m)
    assert sig[4:4 + N].hex() == found["randomizer"]
    return sig.hex(), tries


def searches():
    rows = []
    b = 10
    pk, sk, key = runner_key(SEED, b)

    def bounded(e, m, limit):
        request = {"op": "signBounded", "key": key, "index": e, "message": m.hex(), "limit": limit}
        if len(m) != MSG_LEN or e >= 2 ** b:
            expected = {"signature": None, "tries": 0}
        else:
            signature, tries = signed(sk, e, m, limit)
            expected = {"signature": signature, "tries": tries}
        rows.append(line(request, expected))

    first = randomizer_tries(sk[1], sk[3], 7, MESSAGE, base_of(sk, 7, MESSAGE), 1 << 22, 0)[1]
    bounded(7, MESSAGE, 0)
    bounded(7, MESSAGE, first - 1)
    bounded(7, MESSAGE, first)
    bounded(2 ** b, MESSAGE, 1)                 # outside the pruned key
    bounded(7, MESSAGE[:-1], 1)                 # a 39-byte message

    P, root = bytes(range(N)), bytes(range(N, 2 * N))

    def rand(e, m, base, start, limit):
        request = {"op": "randomizerTries", "P": P.hex(), "root": root.hex(), "index": e, "message": m.hex(),
                   "base": base.to_bytes(N, "big").hex(), "start": start, "limit": limit}
        found, tries = randomizer_tries(P, root, e, m, base, limit, start)
        rows.append(line(request, {"found": found, "tries": tries}))

    def ok(e, m, base):
        return lambda c: sum(xmss.digits(P, root, e, m, ((base + c) % 2 ** (8 * N)).to_bytes(N, "big"))) == T

    def window(e, base, lo, hi):
        """A message whose first success from `lo - 3` on lies in lo..hi-1, with R = base + attempt."""
        for k in range(1 << 20):
            m = hashlib.shake_256(b"window %d" % k).digest(MSG_LEN)
            test = ok(e, m, base)
            if test(lo - 3) or test(lo - 2) or test(lo - 1):
                continue
            hit = next((c for c in range(lo, hi) if test(c)), None)
            if hit is not None:
                return m, hit
        raise SystemExit("no message found")

    # The full search, from a success to the next.
    s1, s2 = successes(ok(7, MESSAGE, 0), 0, 2, 1 << 22)
    rand(7, MESSAGE, 0, 0, 0)                   # no attempts
    rand(7, MESSAGE, 0, 0, s1)                  # one attempt short
    rand(7, MESSAGE, 0, 0, s1 + 1)              # exactly enough
    rand(7, MESSAGE, 0, s1, 1)                  # a start on the success
    rand(7, MESSAGE, 0, s1 + 1, s2 - s1)        # the next success, exactly
    rand(7, MESSAGE, 0, s1 + 1, s2 - s1 - 1)    # one short of it
    # Starts up to eight before a success, limits 4 and 8, at other leaf indices, bases and lengths.
    for e, m, base in [(7, MESSAGE, 0), (2 ** H - 1, MESSAGE, 1 << 80), (171509, bytes(MSG_LEN), 12345),
                       (46122, bytes(range(MSG_LEN + 2)), 0)]:        # the search does not check the length
        first = s1 if (e, base) == (7, 0) else successes(ok(e, m, base), 0, 1, 1 << 22)[0]
        rand(e, m, base, first, 1)
        for k in range(9):
            rand(e, m, base, first - k, 4)
            rand(e, m, base, first - k, 8)
    # Wrapping modulo 2^160: from three below it to a success just past it.
    top = 2 ** (8 * N)
    m, hit = window(7, 0, 0, 8)
    rand(7, m, top - 3, 0, 3 + hit + 1)
    rand(7, m, top - 3, 0, 3 + hit)
    rand(7, m, 0, top - 3, 3 + hit + 1)
    # The carry out of the low 16 bits of R: from 65534 to a success past 65535.
    m, hit = window(7, 0, 65536, 65544)
    rand(7, m, 0, 65534, hit - 65534 + 1)
    rand(7, m, 0, 65534, hit - 65534)
    rand(7, m, 65534, 0, hit - 65534 + 1)
    return rows


# Signing and key generation.

def signing():
    rows = []
    b = 10
    pk, sk, key = runner_key(SEED, b)
    # Upstream's known answer in Tests/Spec.lean, which the build no longer evaluates.
    sig = xmss.sign(sk, 235, MESSAGE)
    spec = spec_values()
    assert pk == spec["lowPublicKey"] and sig == spec["lowSignature"] and xmss.verify(pk, MESSAGE, sig)
    rows.append(line({"op": "sign", "key": key, "index": 235, "message": MESSAGE.hex()}, sig.hex()))
    sig = xmss.sign(sk, 2 ** b - 1, MESSAGE)
    rows.append(line({"op": "sign", "key": key, "index": 2 ** b - 1, "message": MESSAGE.hex()}, sig.hex()))
    rows.append(line({"op": "sign", "key": key, "index": 2 ** b, "message": MESSAGE.hex()}, None))
    rows.append(line({"op": "sign", "key": key, "index": 2 ** H, "message": MESSAGE.hex()}, None))
    rows.append(line({"op": "sign", "key": key, "index": 7, "message": MESSAGE[:-1].hex()}, None))
    for b in (0, 3):
        seed = hashlib.sha256(b"leanXMSS keygen fixture %d" % b).digest()
        pk, _, key = runner_key(seed, b)
        rows.append(line({"op": "keygen", "seed": seed.hex(), "b": b}, {"pk": pk.hex(), "key": key}))
    return rows


def retained():
    seed = hashlib.sha256(b"leanXMSS retained levels fixture").digest()
    pk, _, key = runner_key(seed, 11)
    return [line({"op": "keygen", "seed": seed.hex(), "b": 11}, {"pk": pk.hex(), "key": key})]


# The verification corpus.

def spec_values():
    """The hex literals of Tests/Spec.lean, by name."""
    text = (TESTS / "Spec.lean").read_text()
    values = {}
    for match in re.finditer(r"^def (\w+) : Bytes := hex (\"[0-9a-f]*\"|\((?:\s*\"[0-9a-f]*\"\s*(?:\+\+)?)+\))",
                             text, re.M):
        values[match.group(1)] = bytes.fromhex("".join(re.findall(r"\"([0-9a-f]*)\"", match.group(2))))
    return values


def verify_line(pk, m, sig):
    request = {"op": "verify", "pk": pk.hex(), "message": m.hex(), "signature": sig.hex()}
    return line(request, xmss.verify(pk, m, sig))


def tampered(pk, m, sig):
    return [
        (pk, m, sig),
        (pk, m[::-1], sig),
        (pk, m, flip(sig, 3)),                      # the low bit of the leaf index
        (pk, m, flip(sig, 0, 7)),                   # its high bit
        (pk, m, flip(sig, 4)),                      # the randomizer
        (pk, m, flip(sig, 4 + N + V * N // 2, 3)),  # a chain value
        (pk, m, flip(sig, 4 + N + V * N + 5 * N, 6)),   # a sibling
        (pk, m, flip(sig, SIG - 1)),                # the last sibling
        (flip(pk, 0), m, sig),                      # P
        (flip(pk, N), m, sig),                      # the root
        (pk, m, sig[:-1]),
        (pk, m, sig + b"\0"),
        (pk[:-1], m, sig),
        (pk + b"\0", m, sig),
        (pk, m[:-1], sig),
        (pk, m + b"\0", sig),
    ]


def verification():
    rows = []
    shaken = []
    for old in (TESTS / "VerificationCorpus.jsonl").read_text().splitlines():
        request = json.loads(old)["request"]
        if request["op"] == "keccak":
            rows.append(line(request, xmss.keccak256(bytes.fromhex(request["data"])).hex()))
        elif request["op"] == "shake" and request["data"] not in shaken:
            shaken.append(request["data"])
            # The lengths the scheme reads: none, one node, the key seed and randomizer (N + 32)
            # and all V secrets of a one-time key.
            for size in (0, N, N + 32, V * N):
                shake = {"op": "shake", "data": request["data"], "size": size}
                rows.append(line(shake, xmss.shake256(bytes.fromhex(request["data"]), size).hex()))
    values = spec_values()
    for name in ("low", "high", "mid"):
        pk, sig = values[name + "PublicKey"], values[name + "Signature"]
        assert xmss.verify(pk, MESSAGE, sig), name
        rows.extend(verify_line(*case) for case in tampered(pk, MESSAGE, sig))
    rows.append(verify_line(values["highPublicKey"], MESSAGE, values["lowSignature"]))
    rows.append(verify_line(values["lowPublicKey"], MESSAGE, values["highSignature"]))
    for label, first, last in ((b"low", 0, 7), (b"high", 2 ** H - 1, 2 ** H - 1)):
        seed = hashlib.sha256(b"leanXMSS verification corpus key " + label).digest()
        pk, sk = xmss.keygen_range(seed, first, last)
        for m in (hashlib.shake_256(label + b" message").digest(MSG_LEN), bytes(MSG_LEN)):
            sig = xmss.sign(sk, last, m)
            assert sig is not None and xmss.verify(pk, m, sig)
            rows.extend(verify_line(*case) for case in tampered(pk, m, sig))
    return rows


FIXTURES = {
    "verification": ("VerificationCorpus.jsonl", verification),
    "signing": ("SigningCorpus.jsonl", signing),
    "searches": ("SigningSearches.jsonl", searches),
    "retained": ("RetainedLevels.jsonl", retained),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("fixture", choices=[*FIXTURES, "all"])
    args = parser.parse_args()
    for name in FIXTURES if args.fixture == "all" else [args.fixture]:
        file, make = FIXTURES[name]
        rows = list(dict.fromkeys(make()))      # drop repeated cases, keeping the first
        path = TESTS / file
        path.write_text("".join(row + "\n" for row in rows))
        print(f"wrote {len(rows)} cases to {path.relative_to(FORMAL)}", flush=True)


if __name__ == "__main__":
    main()
