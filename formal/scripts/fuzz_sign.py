#!/usr/bin/env python3
"""Compare key generation and signing across implementations on seeded random keys and messages.

Keys. The specification's key generation `keygen S b` prunes the key to the leaf indices below 2^b, as
`evm/xmss.py`'s `keygen_range(S, 0, 2^b - 1)` and leanVM's `lpq_xmss_secret_key_from_seed_pruned(S, 0, 2^b - 1)`
do: P binds the range and surrogates stand in for the subtrees outside it. The campaign compares the public
key of all of them and the runners' secret key with the one Python's levels give. One more key, over the
top 1024 leaf indices, is outside the specification's key generation (it starts at 0); Python and leanVM sign
with it and every verifier checks the signatures.

Signing. Every implementation signs the same requests, including wrong-length messages, the leaf index 2^b
just outside the key and 2^32 (leanVM's ABI takes a 32-bit index, so it skips that one). The runners sign
with the key their own key generation returned. A fresh signature must verify in every verifier.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
import ctypes
import json
from pathlib import Path
import random
import sys

FORMAL = Path(__file__).resolve().parents[1]
BIN = FORMAL / ".lake/build/bin"
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession  # noqa: E402

from pyxmss import H, MSG_LEN, SIG, runner_key, xmss  # noqa: E402

BLOCK = 1 << 10
INDEX_LIMIT = 1 << H


class Buffer(ctypes.Structure):
    _fields_ = [("data", ctypes.POINTER(ctypes.c_uint8)), ("len", ctypes.c_size_t)]


class LeanVM:
    """leanVM bindings 0.25.0: pruned keys, signing and verification."""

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
        """The signature, or None when leanVM refuses."""
        out = Buffer()
        status = self.lib.lpq_xmss_secret_key_sign(key, message, len(message), index, ctypes.byref(out))
        if status == 1:
            return None  # a checked refusal; 2 is a caught Rust panic, which must not pass as one
        if status != 0:
            raise RuntimeError(f"leanVM returned an unexpected status {status} at index {index}")
        signature = self._take(out)
        if len(signature) != SIG:
            raise RuntimeError(f"leanVM signature of {len(signature)} bytes at index {index}")
        return signature

    def destroy(self, key):
        self.lib.lpq_xmss_secret_key_destroy(key)

    def verify(self, pk, message, signature):
        status = self.lib.lpq_xmss_verify(pk, len(pk), message, len(message), signature, len(signature))
        if status not in (0, 1):
            raise RuntimeError(f"leanVM returned an unexpected status {status}")
        return status == 0


def python_sign(sk, index, message):
    first, last = sk[4], sk[5]
    if len(message) != MSG_LEN or not first <= index <= last:
        return None  # xmss.py asserts these; the comparison records a refusal
    return xmss.sign(sk, index, message)


def campaign(seed, keys, messages, heights):
    """Keys at the given heights b, then random heights up to 10, then one key over the top block."""
    rng = random.Random(seed)
    edge_seeds = [bytes(32), bytes([0xFF]) * 32]
    jobs = []
    for k in range(keys + 1):
        key_seed = edge_seeds[k] if k < len(edge_seeds) else rng.randbytes(32)
        if k == keys:
            b, first, last = None, INDEX_LIMIT - BLOCK, INDEX_LIMIT - 1
        else:
            b = heights[k] if k < len(heights) else rng.randint(0, 10)
            first, last = 0, 2 ** b - 1
        batch = [(first, bytes(MSG_LEN)), (last, bytes([0xFF]) * MSG_LEN)]
        batch += [(rng.randint(first, last), rng.randbytes(MSG_LEN)) for _ in range(messages - 2)]
        if k == 0:
            batch += [(first, rng.randbytes(MSG_LEN - 1)), (first, rng.randbytes(MSG_LEN + 1)),
                      (first, b""), (last + 1, rng.randbytes(MSG_LEN)), (INDEX_LIMIT, rng.randbytes(MSG_LEN))]
        jobs.append(dict(index=k, seed=key_seed, b=b, first=first, last=last, messages=batch))
    return jobs


def run_job(job, library, binaries, reference_messages, reference_height, fast_runner="fast",
            fast_args=()):
    leanvm = LeanVM(library) if library else None
    key_seed, b, first, last = job["seed"], job["b"], job["first"], job["last"]
    rows, comparisons, valid = [], {}, []

    def count(name, n=1):
        comparisons[name] = comparisons.get(name, 0) + n

    if b is None:
        pk, sk = xmss.keygen_range(key_seed, first, last)
        keys = {"python": {"pk": pk.hex()}}
    else:
        pk, sk, key = runner_key(key_seed, b)
        keys = {"python": {"pk": pk.hex(), "key": key}}
        request = {"op": "keygen", "seed": key_seed.hex(), "b": b}
        with RunnerSession(binaries / fast_runner, *fast_args) as fast:
            keys["fast"] = fast.request(request)
        if b <= reference_height:
            with RunnerSession(binaries / "ref") as ref:
                keys["reference"] = ref.request(request)
    lvm_key = None
    if leanvm is not None:
        lvm_key, lvm_pk = leanvm.keygen(key_seed, first, last)
        keys["leanVM"] = {"pk": lvm_pk.hex()}
    for name in keys:
        count(f"keygen/{name}")
    if any(value["pk"] != pk.hex() for value in keys.values()) or any(
            value["key"] != keys["python"]["key"] for value in keys.values() if "key" in value):
        rows.append(dict(kind="keygen", seed=key_seed.hex(), b=b, first=first, last=last,
                         actual={name: value["pk"] for name, value in keys.items()}))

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

    if b is not None:
        runner_key_json = keys["fast"]["key"]
        with RunnerSession(binaries / fast_runner, *fast_args) as fast:
            for (index, message), out in zip(job["messages"], outputs, strict=True):
                out["fast"] = fast.request({"op": "sign", "key": runner_key_json, "index": index,
                                            "message": message.hex()})
        if reference_messages:
            with RunnerSession(binaries / "ref") as ref:
                for (index, message), out in list(zip(job["messages"], outputs, strict=True))[:reference_messages]:
                    out["reference"] = ref.request({"op": "sign", "key": runner_key_json, "index": index,
                                                    "message": message.hex()})

    with RunnerSession(binaries / fast_runner) as fast, RunnerSession(binaries / "ref") as ref:
        for (index, message), out in zip(job["messages"], outputs, strict=True):
            for name in out:
                count(f"sign/{name}")
            row = dict(kind="sign", seed=key_seed.hex(), b=b, first=first, last=last, index=index,
                       message=message.hex())
            if len(set(out.values())) != 1:
                rows.append({**row, "actual": out})
                continue
            signature = out["python"]
            in_range = len(message) == MSG_LEN and first <= index <= last
            if (signature is None) == in_range:
                rows.append({**row, "kind": "refusal", "actual": out})
                continue
            if signature is None:
                count("refusals")
                continue
            request = {"op": "verify", "pk": pk.hex(), "message": message.hex(), "signature": signature}
            raw = (pk, message, bytes.fromhex(signature))
            verdicts = {"fast": fast.request(request), "reference": ref.request(request), "python": xmss.verify(*raw)}
            if leanvm is not None:
                verdicts["leanVM"] = leanvm.verify(*raw)
            for name in verdicts:
                count(f"verify/{name}")
            if not all(verdicts.values()):
                rows.append({**row, "kind": "verify", "actual": verdicts})
            valid.append(dict(request=request, expected=True))
    return dict(index=job["index"], rows=rows, comparisons=comparisons, valid=valid)


def write_report(path, args, jobs, totals, requests, mismatches):
    heights = ", ".join(str(job["b"]) for job in jobs if job["b"] is not None)
    lines = [
        "# Key generation and signing campaign", "",
        f"Parameters: {xmss.N}-byte nodes, {xmss.MSG_LEN}-byte messages, {xmss.SIG}-byte signatures; "
        f"leanVM bindings 0.25.0 {'compared' if args.leanvm else 'not loaded'}"
        + ("; fast runner with --parallel" if args.parallel else "") + ".", "",
        f"Seed {args.seed}: {args.keys} keys of the specification's key generation, at b = {heights}, and one key",
        f"over the top 1024 leaf indices, {args.messages} messages each ({requests} signing requests, including",
        "wrong-length messages and leaf indices outside the key). Each row counts the outputs that took part in a",
        "comparison. The Lean runners take no part in the top key, which the specification's key generation does",
        f"not make; the reference runner generates keys up to b = {args.reference_height} and signs the first",
        f"{args.reference_messages} message(s) of each key. leanVM's ABI takes no leaf index from 2^32 up. A `verify`",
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
    parser.add_argument("--keys", type=int, default=4, help="keys of the specification's key generation (at least 1)")
    parser.add_argument("--messages", type=int, default=6, help="in-range messages per key (at least 2)")
    parser.add_argument("--heights", type=int, nargs="*", default=[0, 3, 7, 10],
                        help="the heights b of the first keys; the others are random up to 10")
    parser.add_argument("--reference-messages", type=int, default=0,
                        help="also sign this many messages of each key with the reference runner")
    parser.add_argument("--reference-height", type=int, default=7,
                        help="also generate the keys up to this height with the reference runner")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--fast-runner", choices=["fast", "fast-native"], default="fast",
                        help="fast executable to compare; fast-native comes from python3 -m hashsig_tools.native")
    parser.add_argument("--parallel", action="store_true",
                        help="generate keys and sign with the fast runner's --parallel")
    parser.add_argument("--leanvm", type=Path, help="shared library linked from leanVM bindings 0.25.0")
    parser.add_argument("--mismatches", type=Path, default=FORMAL / ".lake/sign-mismatches.jsonl")
    parser.add_argument("--emit-valid", type=Path, help="write the fresh valid signatures as a verification corpus")
    parser.add_argument("--report", type=Path, help="write the comparison counts as Markdown")
    args = parser.parse_args()
    if args.keys < 1 or args.messages < 2 or args.workers < 1 or any(not 0 <= h <= 16 for h in args.heights):
        parser.error("--keys must be positive, --messages at least 2, --workers positive, heights 0 to 16")

    jobs = campaign(args.seed, args.keys, args.messages, args.heights)
    totals, valid, failures = {}, [], 0
    args.mismatches.parent.mkdir(parents=True, exist_ok=True)
    with args.mismatches.open("a", encoding="utf-8", buffering=1) as log, \
            ProcessPoolExecutor(max_workers=args.workers) as pool:
        def save(row):
            nonlocal failures
            failures += 1
            log.write(json.dumps({**row, "campaign_seed": args.seed}) + "\n")

        futures = [pool.submit(run_job, job, args.leanvm, args.bin, args.reference_messages, args.reference_height,
                               args.fast_runner, ("--parallel",) if args.parallel else ()) for job in jobs]
        for future in futures:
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
        write_report(args.report, args, jobs, totals, requests, failures)
    print(json.dumps({"seed": args.seed, "keys": len(jobs), "signing_requests": requests,
                      "valid_signatures": len(valid), "comparisons": dict(sorted(totals.items())),
                      "mismatches": failures}, indent=2))
    if failures:
        raise SystemExit(f"mismatches saved to {args.mismatches}")


if __name__ == "__main__":
    main()
