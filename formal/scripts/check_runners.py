#!/usr/bin/env python3
"""Replay the same JSON requests against the reference and fast executables."""

import argparse
import json
from pathlib import Path
import subprocess
from time import perf_counter


def check(binary, corpus, rows):
    requests = "".join(json.dumps(row["request"]) + "\n" for row in rows)
    start = perf_counter()
    run = subprocess.run([binary], input=requests, text=True, capture_output=True, check=True, timeout=300)
    answers = run.stdout.splitlines()
    if len(answers) != len(rows):
        raise SystemExit(f"{binary.name}: expected {len(rows)} responses, got {len(answers)}")
    for number, (row, answer) in enumerate(zip(rows, answers, strict=True), 1):
        if json.loads(answer) != {"ok": row["expected"]}:
            raise SystemExit(f"{binary.name}: mismatch on {corpus}:{number} ({row['request']['op']})")
    print(f"{binary.name}: {len(rows)} cases in {perf_counter() - start:.3f} s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", nargs="+", type=Path)
    parser.add_argument("--bin", type=Path, default=Path(".lake/build/bin"))
    parser.add_argument("--runner", action="append", choices=["ref", "fast", "fast-native"])
    args = parser.parse_args()
    for corpus in args.corpus:
        rows = [json.loads(line) for line in corpus.read_text().splitlines() if line.strip()]
        for runner in args.runner or ("ref", "fast"):
            check(args.bin / runner, corpus, rows)


if __name__ == "__main__":
    main()
