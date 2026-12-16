#!/usr/bin/env python3
"""Compare key generation and signing across implementations on seeded random keys and messages.

Pruned keys. A full XMSS key hashes 2^32 one-time keys, so the campaign uses keys over a leaf range
[first, last], as `evm/xmss.py`'s `keygen_range` and leanVM's `lpq_xmss_secret_key_from_seed_pruned` build
them: P binds the range and surrogates stand in for the subtrees outside it. Such a public key is not the
specification's full-tree key, so the public-key comparison there is between Python and leanVM. The
specification's key generation is compared separately on reduced trees (`keygenReduced`, the proved
`keygenWith` at height h < 32) against Python's tree of the same shape.

Signing. The specification signs with a secret key whose levels from CACHED = 10 up are stored and whose
lower levels are rebuilt from the one-time keys of the leaf's 1024-leaf block. For a pruned key whose range is a
union of aligned 1024-leaf blocks, that is exactly the pruned signer's path: the campaign gives the runners the
Python key's stored levels, indexed by absolute node index, with surrogates outside the range. The runners take
the key in every request, so ranges above 2^20 (whose stored levels would need millions of entries) are signed by
Python and leanVM only, and their signatures still go to every verifier.

Formats. leanVM's signature is the leaf index in four little-endian bytes followed by the specification's
1,890-byte signature; the campaign checks the prefix and compares the rest.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
import ctypes
import hashlib
import json
from pathlib import Path
import random
import sys

from Crypto.Hash import keccak

FORMAL = Path(__file__).resolve().parents[1]
BIN = FORMAL / ".lake/build/bin"
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession  # noqa: E402
sys.path.insert(0, str(FORMAL.parent / "evm"))
import xmss  # noqa: E402

CACHED = 10
BLOCK = 1 << CACHED
INDEX_LIMIT = 1 << xmss.H
RUNNER_LAST = 1 << 20      # the runners sign for keys whose range ends below this


def fast_hashes():
    """pycryptodome's Keccak-256 and hashlib's SHAKE256 in place of xmss.py's pure-Python sponge."""
    xmss.keccak256 = lambda data: keccak.new(digest_bits=256, data=data).digest()
    xmss.shake256 = lambda data, length: hashlib.shake_256(data).digest(length)


class Buffer(ctypes.Structure):
    _fields_ = [("data", ctypes.POINTER(ctypes.c_uint8)), ("len", ctypes.c_size_t)]


class LeanVM:
    """leanVM bindings 0.23.0: pruned keys, signing and verification."""

    def __init__(self, library):
        self.lib = ctypes.CDLL(str(Path(library).resolve()))
        self.lib.lpq_xmss_verify.argtypes = [ctypes.c_char_p, ctypes.c_size_t] * 3
        self.lib.lpq_xmss_verify.restype = ctypes.c_int32
        self.lib.lpq_xmss_secret_key_from_seed_pruned.argtypes = [
            ctypes.c_char_p, ctypes.c_size_t, ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(ctypes.c_void_p)]
        self.lib.lpq_xmss_secret_key_sign.argtypes = [
            ctypes.c_void_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_uint32, ctypes.POINTER(Buffer)]
        self.lib.lpq_xmss_secret_key_public_key.argtypes = [ctypes.c_void_p, ctypes.POINTER(Buffer)]
        self.lib.lpq_xmss_secret_key_destroy.argtypes = [ctypes.c_void_p]

    def _take(self, buffer):
        data = bytes(ctypes.cast(buffer.data, ctypes.POINTER(ctypes.c_uint8 * buffer.len)).contents) if buffer.len else b""
        self.lib.lpq_buffer_free(buffer.data, ctypes.c_size_t(buffer.len))
        return data

    def keygen(self, seed, first, last):
        key = ctypes.c_void_p()
        if self.lib.lpq_xmss_secret_key_from_seed_pruned(seed, len(seed), first, last, ctypes.byref(key)) != 0:
            raise RuntimeError("leanVM rejected a pruned key")
        out = Buffer()
        if self.lib.lpq_xmss_secret_key_public_key(key, ctypes.byref(out)) != 0:
            raise RuntimeError("leanVM returned no public key")
        return key, self._take(out)

    def sign(self, key, index, message):
        """The specification's signature, or None when leanVM refuses. Checks leanVM's index prefix."""
        if not 0 <= index < INDEX_LIMIT:
            raise ValueError("leanVM's ABI takes a 32-bit leaf index")
        out = Buffer()
        if self.lib.lpq_xmss_secret_key_sign(key, message, len(message), index, ctypes.byref(out)) != 0:
            return None
        wire = self._take(out)
        if len(wire) != 4 + xmss.SIG or wire[:4] != index.to_bytes(4, "little"):
            raise RuntimeError(f"leanVM signature of {len(wire)} bytes with prefix {wire[:4].hex()} at index {index}")
        return wire[4:]

    def destroy(self, key):
        self.lib.lpq_xmss_secret_key_destroy(key)

    def verify(self, pk, index, message, signature):
        wire = index.to_bytes(4, "little") + signature
        status = self.lib.lpq_xmss_verify(pk, len(pk), message, len(message), wire, len(wire))
        if status not in (0, 1):
            raise RuntimeError(f"leanVM returned an unexpected status {status}")
        return status == 0


def python_sign(sk, index, message):
    first, last = sk[4], sk[5]
    if len(message) != xmss.MSG_LEN or not first <= index <= last:
        return None  # xmss.py asserts these; the comparison records a refusal
    return xmss.sign(sk, index, message)


def runner_key(sk):
    """The runners' key JSON for a pruned Python key whose range is a union of aligned 1024-leaf blocks: the
    stored levels CACHED..H by absolute node index, each long enough for every sibling a signature in the range
    reads, a surrogate wherever the subtree is outside the range."""
    S, P, prf, root, first, last, levels, surrogate = sk

    def node(z, j):
        offset = j - (first >> z)
        return levels[z][offset] if 0 <= offset < len(levels[z]) else surrogate(z, j)
    upper = [[node(z, j).hex() for j in range(((last >> z) | 1) + 1)] for z in range(CACHED, xmss.H)]
    upper.append([root.hex()])
    return {"seed": S.hex(), "P": P.hex(), "prf": prf.hex(), "root": root.hex(), "upper": upper}


def ranges(rng, keys):
    """Block-aligned ranges: one at index 0, one at the top of the index space, then random ones of one or two
    blocks, mostly low enough for the runners to sign."""
    out = [(0, 2 * BLOCK - 1), (INDEX_LIMIT - BLOCK, INDEX_LIMIT - 1)]
    while len(out) < keys:
        blocks = rng.randint(1, 2)
        top = RUNNER_LAST if rng.randrange(4) else INDEX_LIMIT
        first = rng.randrange(top // BLOCK - blocks + 1) * BLOCK
        out.append((first, first + blocks * BLOCK - 1))
    return out[:keys]


def campaign(seed, keys, messages):
    rng = random.Random(seed)
    edge_seeds = [bytes(32), bytes([0xFF]) * 32]
    jobs = []
    for k, (first, last) in enumerate(ranges(rng, keys)):
        key_seed = edge_seeds[k] if k < len(edge_seeds) else rng.randbytes(32)
        batch = [(first, bytes(xmss.MSG_LEN)), (last, bytes([0xFF]) * xmss.MSG_LEN)]
        batch += [(rng.randint(first, last), rng.randbytes(xmss.MSG_LEN)) for _ in range(messages - 2)]
        if k == 0:
            batch += [(first, rng.randbytes(xmss.MSG_LEN - 1)), (first, rng.randbytes(xmss.MSG_LEN + 1)),
                      (first, b""), (last + 1, rng.randbytes(xmss.MSG_LEN)),
                      (INDEX_LIMIT, rng.randbytes(xmss.MSG_LEN))]
        jobs.append(dict(index=k, seed=key_seed, first=first, last=last, messages=batch))
    return jobs


def run_job(job, library, binaries, reference_messages, fast_runner="fast"):
    fast_hashes()
    leanvm = LeanVM(library) if library else None
    key_seed, first, last = job["seed"], job["first"], job["last"]
    rows, comparisons, valid = [], {}, []

    def count(name, n=1):
        comparisons[name] = comparisons.get(name, 0) + n

    pk, sk = xmss.keygen_range(key_seed, first, last)
    keys = {"python": pk.hex()}
    lean_key = runner_key(sk) if last < RUNNER_LAST else None
    lvm_key = None
    if leanvm is not None:
        lvm_key, lvm_pk = leanvm.keygen(key_seed, first, last)
        keys["leanVM"] = lvm_pk.hex()
    for name in keys:
        count(f"prunedKeygen/{name}")
    if len(set(keys.values())) != 1:
        rows.append(dict(kind="prunedKeygen", seed=key_seed.hex(), first=first, last=last, actual=keys))

    outputs = []
    try:
        for index, message in job["messages"]:
            out = {"python": python_sign(sk, index, message)}
            if leanvm is not None and index < INDEX_LIMIT:
                out["leanVM"] = leanvm.sign(lvm_key, index, message)
            outputs.append({name: sig.hex() if sig is not None else None for name, sig in out.items()})
    finally:
        if lvm_key is not None:
            leanvm.destroy(lvm_key)

    if lean_key is not None:
        with RunnerSession(binaries / fast_runner) as fast:
            for (index, message), out in zip(job["messages"], outputs, strict=True):
                if first <= index <= last or index >= INDEX_LIMIT:   # the specification does not know the range
                    out["fast"] = fast.request({"op": "sign", "key": lean_key, "index": index, "message": message.hex()})
        if reference_messages:
            with RunnerSession(binaries / "ref") as ref:
                for (index, message), out in list(zip(job["messages"], outputs, strict=True))[:reference_messages]:
                    out["reference"] = ref.request({"op": "sign", "key": lean_key, "index": index,
                                                    "message": message.hex()})

    with RunnerSession(binaries / fast_runner) as fast, RunnerSession(binaries / "ref") as ref:
        for (index, message), out in zip(job["messages"], outputs, strict=True):
            for name in out:
                count(f"sign/{name}")
            row = dict(kind="sign", seed=key_seed.hex(), first=first, last=last, index=index, message=message.hex())
            if len(set(out.values())) != 1:
                rows.append({**row, "actual": out})
                continue
            signature = out["python"]
            in_range = len(message) == xmss.MSG_LEN and first <= index <= last
            if (signature is None) == in_range:
                rows.append({**row, "kind": "refusal", "actual": out})
                continue
            if signature is None:
                count("refusals")
                continue
            request = {"op": "verify", "pk": pk.hex(), "index": index, "message": message.hex(), "signature": signature}
            raw = (pk, index, message, bytes.fromhex(signature))
            verdicts = {"fast": fast.request(request), "reference": ref.request(request), "python": xmss.verify(*raw)}
            if leanvm is not None:
                verdicts["leanVM"] = leanvm.verify(*raw)
            for name in verdicts:
                count(f"verify/{name}")
            if not all(verdicts.values()):
                rows.append({**row, "kind": "verify", "actual": verdicts})
            valid.append(dict(request=request, expected=True))
    return dict(index=job["index"], rows=rows, comparisons=comparisons, valid=valid)


def python_reduced(seed, height):
    """The specification's key generation over 2^height leaves (`keygenWith`), as the runners report it."""
    P, prf = xmss.keys(seed)
    levels = xmss.merkle(P, 0, [xmss.wots_pk(P, seed, e) for e in range(2**height)], height)
    root = levels[height][0]
    return {"pk": (root + P).hex(), "key": {"seed": seed.hex(), "P": P.hex(), "prf": prf.hex(), "root": root.hex(),
                                             "upper": [[x.hex() for x in level] for level in levels[min(height, CACHED):]]}}


def reduced_job(job, binaries, fast_runner="fast"):
    fast_hashes()
    seed, height, with_reference = job
    out = {"python": python_reduced(seed, height)}
    with RunnerSession(binaries / fast_runner) as fast:
        out["fast"] = fast.request({"op": "keygenReduced", "seed": seed.hex(), "height": height})
    if with_reference:
        with RunnerSession(binaries / "ref") as ref:
            out["reference"] = ref.request({"op": "keygenReduced", "seed": seed.hex(), "height": height})
    same = all(value == out["python"] for value in out.values())
    return seed, height, {name: value["pk"] for name, value in out.items()}, same


def write_report(path, args, totals, requests, mismatches):
    lines = [
        "# Key generation and signing campaign", "",
        f"Seed {args.seed}: {args.keys} pruned keys of one or two aligned 1024-leaf blocks (the first key starts at",
        f"index 0, the second ends at the top of the index space), {args.messages} messages each ({requests} signing",
        f"requests, including wrong-length messages and indices outside the range), and reduced-tree key generation",
        f"at heights {', '.join(map(str, args.heights))}. Each row counts the outputs that took part in a comparison.",
        "The Lean runners sign only for keys whose range ends below 2^20 (they take the stored levels in every",
        "request) and only at indices the specification knows; leanVM's ABI takes no index from 2^32 up. A `verify`",
        "row counts the fresh signatures that verifier had to accept. A mismatch fails the campaign.", "",
        "| Comparison | Count |", "| --- | ---: |",
    ]
    lines += [f"| {name} | {count} |" for name, count in sorted(totals.items())]
    lines += ["", f"Mismatches: {mismatches}."]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=int, default=829)
    parser.add_argument("--keys", type=int, default=4, help="pruned keys (at least 2: one at index 0, one at the top)")
    parser.add_argument("--messages", type=int, default=6, help="in-range messages per key (at least 2)")
    parser.add_argument("--heights", type=int, nargs="*", default=[0, 3, 7, 10],
                        help="reduced-tree heights for keygenReduced against Python")
    parser.add_argument("--reference-messages", type=int, default=0,
                        help="also sign this many messages of each runner-signed key with the native reference runner")
    parser.add_argument("--reference-height", type=int, default=7,
                        help="also run keygenReduced in the reference runner up to this height")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--fast-runner", choices=["fast", "fast-native"], default="fast",
                        help="fast executable to compare; fast-native comes from python3 -m hashsig_tools.native")
    parser.add_argument("--leanvm", type=Path, help="shared library linked from leanVM bindings 0.23.0")
    parser.add_argument("--mismatches", type=Path, default=FORMAL / ".lake/sign-mismatches.jsonl")
    parser.add_argument("--emit-valid", type=Path, help="write the fresh valid signatures as a verification corpus")
    parser.add_argument("--report", type=Path, help="write the comparison counts as Markdown")
    args = parser.parse_args()
    if args.keys < 2 or args.messages < 2 or args.workers < 1 or any(not 0 <= h < xmss.H for h in args.heights):
        parser.error("--keys and --messages must be at least 2, --workers positive, heights below 32")

    jobs = campaign(args.seed, args.keys, args.messages)
    seed_rng = random.Random(f"reduced-{args.seed}")
    reduced = [(seed_rng.randbytes(32), h, h <= args.reference_height) for h in args.heights]
    totals, valid, failures = {}, [], 0
    args.mismatches.parent.mkdir(parents=True, exist_ok=True)
    with args.mismatches.open("a", encoding="utf-8", buffering=1) as log, \
            ProcessPoolExecutor(max_workers=args.workers) as pool:
        def save(row):
            nonlocal failures
            failures += 1
            log.write(json.dumps({**row, "campaign_seed": args.seed}) + "\n")

        key_futures = [pool.submit(run_job, job, args.leanvm, args.bin, args.reference_messages, args.fast_runner) for job in jobs]
        reduced_futures = [pool.submit(reduced_job, job, args.bin, args.fast_runner) for job in reduced]
        for future in reduced_futures:
            seed, height, pks, same = future.result()
            for name in pks:
                totals[f"reducedKeygen/{name}"] = totals.get(f"reducedKeygen/{name}", 0) + 1
            if not same:
                save(dict(kind="reducedKeygen", seed=seed.hex(), height=height, actual=pks))
        for future in key_futures:
            result = future.result()
            for name, n in result["comparisons"].items():
                totals[name] = totals.get(name, 0) + n
            for row in result["rows"]:
                save(row)
            valid += result["valid"]
    if args.emit_valid:
        args.emit_valid.parent.mkdir(parents=True, exist_ok=True)
        args.emit_valid.write_text("".join(json.dumps(row) + "\n" for row in valid), encoding="utf-8")
    requests = sum(len(job["messages"]) for job in jobs)
    if args.report:
        write_report(args.report, args, totals, requests, failures)
    print(json.dumps({"seed": args.seed, "keys": len(jobs), "signing_requests": requests,
                      "valid_signatures": len(valid), "comparisons": dict(sorted(totals.items())),
                      "mismatches": failures}, indent=2))
    if failures:
        raise SystemExit(f"mismatches saved to {args.mismatches}")


if __name__ == "__main__":
    main()
