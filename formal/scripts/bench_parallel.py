#!/usr/bin/env python3
"""Compare serial and parallel XMSS runners on Linux with disposable benchmark keys."""

import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession


@contextmanager
def pinned(binary, cpus, *flags):
    affinity = os.sched_getaffinity(0)
    previous = os.environ.get("LEAN_NUM_THREADS")
    try:
        os.sched_setaffinity(0, cpus)
        os.environ["LEAN_NUM_THREADS"] = str(len(cpus))
        with RunnerSession(binary, *flags) as runner:
            yield runner
    finally:
        os.sched_setaffinity(0, affinity)
        if previous is None:
            del os.environ["LEAN_NUM_THREADS"]
        else:
            os.environ["LEAN_NUM_THREADS"] = previous


def measure(binary, cpus, count, fixture, baseline, cache):
    key = fixture["key"]
    pub = key["root"] + key["P"]
    keygen = dict(op="keygenReduced", height=10, seed="00" * 32)
    times = {}
    flags = ["--cache-block"] if cache else []
    # Give a previous parallel binary the same CPU allocation as the candidate.
    control = (baseline, cpus, "--parallel") if baseline else (binary, cpus[:1])
    with (
        pinned(*control, *flags) as reference,
        pinned(binary, cpus, "--parallel", *flags) as parallel,
    ):
        for i in range(-1, count):
            index = 1023 if i < 0 else i
            sign = dict(fixture, op="signBounded", index=index, limit=2**32)
            requests = (sign,) if cache or baseline else (keygen, sign)
            for request in requests:
                pair = []
                for runner in ((reference, parallel) if i % 2 == 0 else (parallel, reference)):
                    start = perf_counter_ns()
                    result = runner.request(request)
                    pair.append(((perf_counter_ns() - start) / 1e6, result))
                if pair[0][1] != pair[1][1]:
                    raise SystemExit(f"{request['op']} mismatch at iteration {i}")
                if i >= 0:
                    if i % 2:
                        pair.reverse()
                    times.setdefault(request["op"], []).append((pair[0][0], pair[1][0]))
            signature = result["signature"]
            if not signature or not reference.request(dict(op="verify", pk=pub, index=index,
                                                        message=fixture["message"], signature=signature)):
                raise SystemExit(f"Verification failed at index {index}")
    for op, pairs in times.items():
        a, b = zip(*pairs)
        print(f"{len(cpus):2} {op:14} {median(a):8.3f} {median(b):8.3f} "
              f"{median(x / y for x, y in pairs):6.2f}x {sum(y < x for x, y in pairs)}/{count}",
              flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", choices=("fast", "fast-native"), default="fast-native")
    parser.add_argument("--runs", type=int, default=32)
    parser.add_argument("--cores", type=int, nargs="+")
    parser.add_argument("--cache-block", action="store_true",
                        help="Measure signing on hits after warming the same block in both runners")
    parser.add_argument("--baseline", type=Path,
                        help="Compare signing to an earlier --parallel runner on the same cores")
    args = parser.parse_args()
    cpus = sorted(os.sched_getaffinity(0))
    counts = args.cores or [n for n in (1, 2, 4, 8, 16, 32) if n <= len(cpus)]
    if not 1 <= args.runs <= 1023 or not all(1 <= n <= len(cpus) for n in counts):
        parser.error("Use 1–1023 runs and core counts within the available affinity mask")
    fixture = json.loads((FORMAL / "Tests/SigningCorpus.jsonl").read_text().splitlines()[0])
    print("CPUs operation      prior ms   par. ms  paired speedup  wins" if args.baseline else
          "CPUs operation      serial ms  par. ms  paired speedup  wins")
    for n in counts:
        measure(FORMAL / ".lake/build/bin" / args.runner, cpus[:n], args.runs,
                fixture["request"], args.baseline, args.cache_block)


if __name__ == "__main__":
    main()
