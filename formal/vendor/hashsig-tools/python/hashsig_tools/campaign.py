"""Run seeded verifier comparisons and preserve inputs that disagree."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes
import json
from pathlib import Path
import random


def load_native_verifier(library, symbol):
    verify = getattr(ctypes.CDLL(str(library.resolve())), symbol)
    verify.argtypes = [ctypes.c_char_p, ctypes.c_size_t] * 3
    verify.restype = ctypes.c_int32

    def accepts(pk, message, signature):
        result = verify(pk, len(pk), message, len(message), signature, len(signature))
        if result not in (0, 1):
            raise RuntimeError(f"leanVM returned an unexpected status {result}")
        return result == 0

    return accepts


def mutate_bytes(data, lo, hi, rng):
    changed = bytearray(data)
    if lo is not None:
        changed[rng.randrange(lo, hi)] ^= rng.randrange(1, 256)
    elif rng.randrange(2):
        at = rng.randrange(len(changed))
        del changed[at:at + rng.randint(1, 4)]
    else:
        at = rng.randrange(len(changed) + 1)
        changed[at:at] = rng.randbytes(rng.randint(1, 4))
    return changed


def batches(cases, size):
    return [cases[i:i + size] for i in range(0, len(cases), size)]


def write_coverage_table(path, by_kind, branches, notes):
    kinds = sorted({kind for kind, _ in by_kind})
    columns = [*branches, *sorted({branch for _, branch in by_kind} - set(branches))]
    lines = [
        "# Verification regions and observed exits", "",
        "Rows identify the mutation. Columns count the exit reported by the reference runner.",
        *notes, "",
        "| Region | " + " | ".join(columns) + " | Total |",
        "| --- | " + " | ".join(["---:"] * (len(columns) + 1)) + " |",
    ]
    totals = [0] * len(columns)
    for kind in kinds:
        counts = [by_kind[kind, branch] for branch in columns]
        lines.append("| " + " | ".join(map(str, [kind, *counts, sum(counts)])) + " |")
        totals = [total + count for total, count in zip(totals, counts, strict=True)]
    lines.append("| **Total** | " + " | ".join(map(str, [*totals, sum(totals)])) + " |")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_campaign(*, description, formal, corpus, mutate, execute, batch_size, branches, coverage_min,
                 coverage_notes, expected_exit, solidity_compatible, solidity_disagreements):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--corpus", type=Path, default=formal / "Tests" / corpus)
    parser.add_argument("--extra-corpus", type=Path, action="append", default=[],
                        help="more verification rows to mutate, such as a signing campaign's fresh signatures")
    parser.add_argument("--bin", type=Path, default=formal / ".lake/build/bin")
    parser.add_argument("--fast-runner", choices=["fast", "fast-native"], default="fast",
                        help="fast executable to compare; fast-native comes from python3 -m hashsig_tools.native")
    parser.add_argument("--replay", type=Path, help="re-evaluate saved verification requests")
    parser.add_argument("--seed", type=int, default=829)
    parser.add_argument("--mutations", type=int, default=4096)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--mismatches", type=Path, default=formal / ".lake/verify-mismatches.jsonl")
    parser.add_argument("--coverage-table", type=Path, help="write the mutation-by-exit Markdown table")
    parser.add_argument("--leanvm", type=Path, help="shared library linked from leanVM bindings 0.25.0")
    parser.add_argument("--solidity", action="store_true")
    args = parser.parse_args()
    if args.replay and args.replay.resolve() == args.mismatches.resolve():
        parser.error("use a separate --mismatches file for replay")
    if args.mutations < 0 or args.workers < 1:
        parser.error("--mutations must be nonnegative and --workers must be positive")

    sources = [args.replay] if args.replay else [args.corpus, *args.extra_corpus]
    rows = [json.loads(line) for path in sources for line in path.read_text().splitlines() if line.strip()]
    if args.replay:
        cases = [(row.get("mutation", "replay"), row["request"]) for row in rows
                 if row["request"]["op"] == "verify"]
    else:
        cases = list(mutate(rows, random.Random(args.seed), args.mutations))
    if not cases:
        parser.error("no verification cases")

    args.mismatches.parent.mkdir(parents=True, exist_ok=True)
    exits, by_kind, comparisons = Counter(), Counter(), Counter()
    evm_cases = []
    failures = 0
    with args.mismatches.open("a", encoding="utf-8", buffering=1) as log:
        def save(row):
            nonlocal failures
            failures += 1
            log.write(json.dumps(row) + "\n")

        jobs = batches(cases, batch_size)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for batch in pool.map(execute, jobs, [args.leanvm] * len(jobs), [args.bin] * len(jobs),
                                  [args.fast_runner] * len(jobs)):
                for kind, request, trace, answers in batch:
                    expected, branch = trace["valid"], trace["branch"]
                    exits[branch] += 1
                    by_kind[kind, branch] += 1
                    comparisons.update(answers.keys())
                    row = dict(request=request, expected=expected, seed=args.seed, mutation=kind, branch=branch)
                    wanted = expected_exit(kind)
                    if wanted is not None and wanted != branch:
                        row["expectedBranch"] = wanted
                    if "expectedBranch" in row or any(answer != expected for answer in answers.values()):
                        save({**row, "actual": answers})
                    if args.solidity and solidity_compatible(request):
                        evm_cases.append(row)
        if args.solidity:
            comparisons["solidity"] = len(evm_cases)
            for row in solidity_disagreements(evm_cases):
                save(row)

    print(json.dumps({
        "seed": args.seed, "cases": len(cases), "branches": dict(sorted(exits.items())),
        "mutation_branches": {f"{kind}/{branch}": count for (kind, branch), count in sorted(by_kind.items())},
        "comparisons": dict(sorted(comparisons.items())), "mismatches": failures,
    }, indent=2))
    if args.coverage_table:
        write_coverage_table(args.coverage_table, by_kind, branches, coverage_notes)
    if unexpected := exits.keys() - set(branches):
        raise SystemExit(f"unrecognized reference branches: {', '.join(sorted(unexpected))}")
    if not args.replay and args.mutations >= coverage_min and (missing := set(branches) - exits.keys()):
        raise SystemExit(f"unreached branches: {', '.join(sorted(missing))}")
    if failures:
        raise SystemExit(f"mismatches saved to {args.mismatches}")
