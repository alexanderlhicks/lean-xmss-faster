#!/usr/bin/env python3
"""Compare seeded XMSS mutations and record the actual reference exits."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

from Crypto.Hash import keccak
from runner_session import RunnerSession

FORMAL = Path(__file__).resolve().parents[1]
BIN = FORMAL / ".lake/build/bin"
EVM = FORMAL.parent / "evm"
sys.path.insert(0, str(EVM))
import xmss

FIELDS = ("pk", "message", "signature")
BRANCHES = ("pkLength", "index", "messageLength", "signatureLength", "digits", "root", "accept")
INDEX_LIMIT = 1 << xmss.H
CHAINS_END = (1 + xmss.V) * xmss.N
CACHE_DEPTH = 10
LOW_PATH_END = CHAINS_END + CACHE_DEPTH * xmss.N
RANGES = {
    "pkLength": ("pk", None, None),
    "messageLength": ("message", None, None),
    "signatureLength": ("signature", None, None),
    "pkRoot": ("pk", 0, xmss.N),
    "pkSeed": ("pk", xmss.N, 2 * xmss.N),
    "message": ("message", 0, xmss.MSG_LEN),
    "randomizer": ("signature", 0, xmss.N),
    "wotsChains": ("signature", xmss.N, CHAINS_END),
    "pathLow": ("signature", CHAINS_END, LOW_PATH_END),
    "pathUpper": ("signature", LOW_PATH_END, xmss.SIG),
}


DIGIT_SUM = [(b >> 6) + (b >> 4 & 3) + (b >> 2 & 3) + (b & 3) for b in range(256)]
REGRINDS = ("randomizerRegrind", "messageRegrind")


def regrind(kind, request):
    """Replace the randomizer, or the message, by another whose digest digits also sum to T. The digit check
    passes, the chains then run from the wrong positions, and only the final root comparison rejects."""
    rng = random.Random(request.pop("regrind"))
    pk, message, signature = (bytes.fromhex(request[field]) for field in FIELDS)
    root, P, index = pk[:xmss.N], pk[xmss.N:], request["index"]
    R = signature[:xmss.N]
    tries = 0
    while True:
        tries += 1
        candidate_R = rng.randbytes(xmss.N) if kind == "randomizerRegrind" else R
        candidate_m = rng.randbytes(xmss.MSG_LEN) if kind == "messageRegrind" else message
        d = keccak.new(digest_bits=256, data=candidate_R + P + root + xmss.FRAME + candidate_m + xmss.be32(index)).digest()
        if sum(DIGIT_SUM[b] for b in d[:xmss.V // 4]) == xmss.T and (candidate_R, candidate_m) != (R, message):
            break
    request["signature"] = (candidate_R + signature[xmss.N:]).hex()
    request["message"] = candidate_m.hex()
    return request, tries


def mutations(corpus, rng, count, regrinds=0):
    bases = [row["request"] for row in corpus
             if row["request"]["op"] == "verify" and row["expected"] is True]
    if not bases:
        raise ValueError("the corpus needs a valid signature")
    for base in bases:
        yield "valid", base
    yield "indexAtLimit", {**bases[0], "index": INDEX_LIMIT}
    yield "indexPastLimit", {**bases[0], "index": INDEX_LIMIT + 1}
    kinds = [*RANGES, "indexInRange", "indexOutOfRange"]
    for i in range(count):
        if i % len(kinds) == 0:
            rng.shuffle(kinds)
        kind = kinds[i % len(kinds)]
        request = rng.choice(bases).copy()
        if kind == "indexInRange":
            request["index"] ^= 1 << rng.randrange(xmss.H)
        elif kind == "indexOutOfRange":
            request["index"] = INDEX_LIMIT + rng.randrange(2, 1 << rng.randint(2, 32))
        else:
            field, lo, hi = RANGES[kind]
            data = bytearray.fromhex(request[field])
            if lo is None:
                if rng.randrange(2):
                    at = rng.randrange(len(data))
                    del data[at:at + rng.randint(1, 4)]
                else:
                    at = rng.randrange(len(data) + 1)
                    data[at:at] = rng.randbytes(rng.randint(1, 4))
            else:
                data[rng.randrange(lo, hi)] ^= rng.randrange(1, 256)
            request[field] = data.hex()
        yield kind, request
    for kind in REGRINDS:
        for _ in range(regrinds):
            yield kind, {**rng.choice(bases), "regrind": rng.getrandbits(64)}


def native_verifier(library):
    verify = ctypes.CDLL(str(library.resolve())).lpq_xmss_verify
    verify.argtypes = [ctypes.c_char_p, ctypes.c_size_t] * 3
    verify.restype = ctypes.c_int32

    def accepts(pk, index, message, signature):
        # The release's wire format prefixes the separate audit index in little-endian order.
        wire_sig = index.to_bytes(4, "little") + signature
        result = verify(pk, len(pk), message, len(message), wire_sig, len(wire_sig))
        if result not in (0, 1):
            raise RuntimeError(f"leanVM returned an unexpected status {result}")
        return result == 0

    return accepts


def execute(batch, library, binaries):
    xmss.keccak256 = lambda data: keccak.new(digest_bits=256, data=data).digest()
    leanvm = native_verifier(library) if library else None
    with RunnerSession(binaries / "ref") as ref, RunnerSession(binaries / "fast") as fast:
        results = []
        for kind, request in batch:
            if "regrind" in request:
                request, _ = regrind(kind, dict(request))
            trace = ref.request({**request, "op": "verifyTrace"})
            pk, message, signature = (bytes.fromhex(request[field]) for field in FIELDS)
            index = request["index"]
            answers = {"fast": fast.request(request), "python": xmss.verify(pk, index, message, signature)}
            if leanvm is not None and index < INDEX_LIMIT:
                answers["leanVM"] = leanvm(pk, index, message, signature)
            results.append((kind, request, trace, answers))
    return results


def batches(cases, size):
    return [cases[i:i + size] for i in range(0, len(cases), size)]


def solidity_disagreements(cases):
    if not cases:
        return
    with tempfile.TemporaryDirectory(prefix="xmss-solidity-", dir=FORMAL / ".lake") as stage:
        root = Path(stage)
        for folder in ("src", "test", "cache"):
            (root / folder).mkdir()
        shutil.copyfile(EVM / "foundry.toml", root / "foundry.toml")
        shutil.copyfile(EVM / "src/LeanXmss.sol", root / "src/LeanXmss.sol")
        shutil.copyfile(FORMAL / "scripts/RunnerDifferential.t.sol", root / "test/RunnerDifferential.t.sol")
        for batch in batches(cases, 512):
            with (root / "cache/differential.bin").open("wb") as stream:
                for row in batch:
                    request = row["request"]
                    pk, message, sig = (bytes.fromhex(request[field]) for field in FIELDS)
                    stream.write(pk[:xmss.N].ljust(32, b"\0") + pk[xmss.N:].ljust(32, b"\0"))
                    stream.write(request["index"].to_bytes(32, "big"))
                    stream.write(message[:32] + message[32:].ljust(32, b"\0"))
                    stream.write(int(row["expected"]).to_bytes(32, "big") + len(sig).to_bytes(32, "big") + sig)
            run = subprocess.run(["forge", "test", "--offline", "--color", "never", "-vv"],
                                 cwd=root, capture_output=True, text=True, timeout=300)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            for i in re.findall(r"^\s*XMSS_DIFFERENTIAL_MISMATCH: (\d+)\s*$", run.stdout, flags=re.M):
                row = batch[int(i)]
                yield {**row, "actual": {"solidity": not row["expected"]}}


def write_coverage_table(path, by_kind):
    kinds = sorted({kind for kind, _ in by_kind})
    branches = [*BRANCHES, *sorted({branch for _, branch in by_kind} - set(BRANCHES))]
    lines = [
        "# Verification regions and observed exits", "",
        "Rows identify the mutation. Columns count the exit reported by the reference runner.",
        "The authentication path is split below height 10 and from height 10 up. A regrind row replaces the",
        "randomizer, or the message, by another whose digest digits also sum to T: the digit check passes and the",
        "chains run from the wrong positions.", "",
        "| Region | " + " | ".join(branches) + " | Total |",
        "| --- | " + " | ".join(["---:"] * (len(branches) + 1)) + " |",
    ]
    totals = [0] * len(branches)
    for kind in kinds:
        counts = [by_kind[kind, branch] for branch in branches]
        lines.append("| " + " | ".join(map(str, [kind, *counts, sum(counts)])) + " |")
        totals = [total + count for total, count in zip(totals, counts, strict=True)]
    lines.append("| **Total** | " + " | ".join(map(str, [*totals, sum(totals)])) + " |")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, default=FORMAL / "Tests/VerificationCorpus.jsonl")
    parser.add_argument("--extra-corpus", type=Path, action="append", default=[],
                        help="more verification rows, such as the fresh signatures of fuzz_sign.py --emit-valid")
    parser.add_argument("--regrinds", type=int, default=64,
                        help="cases of each regrind kind (each searches about 130,000 candidates)")
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("--replay", type=Path, help="re-evaluate saved verification requests")
    parser.add_argument("--seed", type=int, default=829)
    parser.add_argument("--mutations", type=int, default=4096)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--mismatches", type=Path, default=FORMAL / ".lake/verify-mismatches.jsonl")
    parser.add_argument("--coverage-table", type=Path)
    parser.add_argument("--leanvm", type=Path, help="shared library linked from leanVM bindings 0.23.0")
    parser.add_argument("--solidity", action="store_true")
    args = parser.parse_args()
    if args.replay and args.replay.resolve() == args.mismatches.resolve():
        parser.error("use a separate --mismatches file for replay")
    if args.mutations < 0 or args.regrinds < 0 or args.workers < 1:
        parser.error("--mutations must be nonnegative and --workers must be positive")

    sources = [args.replay] if args.replay else [args.corpus, *args.extra_corpus]
    rows = [json.loads(line) for path in sources for line in path.read_text().splitlines() if line.strip()]
    cases = ([(row.get("mutation", "replay"), row["request"]) for row in rows
              if row["request"]["op"] == "verify"] if args.replay
             else list(mutations(rows, random.Random(args.seed), args.mutations, args.regrinds)))
    if not cases:
        parser.error("no verification cases")
    args.mismatches.parent.mkdir(parents=True, exist_ok=True)
    branches, by_kind, comparisons = Counter(), Counter(), Counter()
    evm_cases = []
    failures = 0

    with args.mismatches.open("a", encoding="utf-8", buffering=1) as log:
        def save(row):
            nonlocal failures
            failures += 1
            log.write(json.dumps(row) + "\n")

        # A regrind case searches about a second for its candidate: small batches spread them over the workers.
        plain = [case for case in cases if "regrind" not in case[1]]
        jobs = batches(plain, 256) + batches([case for case in cases if "regrind" in case[1]], 8)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for batch in pool.map(execute, jobs, [args.leanvm] * len(jobs), [args.bin] * len(jobs)):
                for kind, request, trace, answers in batch:
                    expected, branch = trace["valid"], trace["branch"]
                    branches[branch] += 1
                    by_kind[kind, branch] += 1
                    comparisons.update(answers.keys())
                    row = dict(request=request, expected=expected, seed=args.seed, mutation=kind, branch=branch)
                    if any(answer != expected for answer in answers.values()):
                        save({**row, "actual": answers})
                    if (args.solidity and request["index"] < INDEX_LIMIT
                            and len(request["pk"]) == 4 * xmss.N and len(request["message"]) == 2 * xmss.MSG_LEN):
                        evm_cases.append(row)
        if args.solidity:
            comparisons["solidity"] = len(evm_cases)
            for row in solidity_disagreements(evm_cases):
                save(row)

    print(json.dumps({
        "seed": args.seed, "cases": len(cases), "branches": dict(branches),
        "comparisons": dict(comparisons), "mismatches": failures,
    }, indent=2))
    if args.coverage_table:
        write_coverage_table(args.coverage_table, by_kind)
    if unexpected := branches.keys() - set(BRANCHES):
        raise SystemExit(f"unrecognized reference branches: {', '.join(sorted(unexpected))}")
    if not args.replay and args.mutations >= len(RANGES) + 2 and (missing := set(BRANCHES) - branches.keys()):
        raise SystemExit(f"unreached branches: {', '.join(sorted(missing))}")
    if failures:
        raise SystemExit(f"mismatches saved to {args.mismatches}")


if __name__ == "__main__":
    main()
