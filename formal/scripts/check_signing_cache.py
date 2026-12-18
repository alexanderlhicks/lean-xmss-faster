#!/usr/bin/env python3
"""Compare serial and parallel XMSS runners across cache and block changes."""

import argparse
import json
from pathlib import Path
import sys

FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession

WIDTH, SPAN = 2048, 32 * 2048   # Fast.randomizerTriesUsing: tasks of WIDTH trials, windows of 32 tasks


def check_search(serial, parallel):
    for line in (FORMAL / "Tests/SigningSearches.jsonl").read_text().splitlines():
        case = json.loads(line)
        if parallel.request(case["request"]) != case["expected"]:
            raise SystemExit("Parallel search disagrees with SigningSearches.jsonl")

    # Find inputs whose first two hits are in different tasks of the second window, so the lower
    # counter must win across tasks.
    query = dict(op="randomizerTries", P="00" * 20, root="00" * 20, message=bytes(range(40)).hex(),
                 base="00" * 20)
    for index in range(1 << 12):
        query["index"] = index
        first = serial.request(dict(query, start=0, limit=2**22))["tries"] - 1
        second = first + serial.request(dict(query, start=first + 1, limit=2**22))["tries"]
        if SPAN + WIDTH <= first and second < 2 * SPAN and first // WIDTH != second // WIDTH:
            break
    else:
        raise SystemExit("no search inputs with two hits in the second window")
    cases = [
        (first - WIDTH + 1, WIDTH + 1),     # last trial of a full task
        (first - WIDTH, WIDTH + 1),         # hit in the caller's one-trial tail
        (first - WIDTH, 2 * WIDTH),         # first trial of the second task
        (first - SPAN, SPAN),               # exact exhaustion
        (first - SPAN, SPAN + 1),           # first trial of the next window
        (0, first), (0, first + 1), (0, 2**32),
    ]
    for start, limit in cases:
        request = dict(query, start=start, limit=limit)
        expected = serial.request(request)
        hit = start + limit > first
        if (expected["tries"] != min(limit, first - start + 1)
                or (expected["found"] is not None) != hit
                or parallel.request(request) != expected):
            raise SystemExit(f"Parallel search mismatch at offset {start} with limit {limit}")
    # Cross the 160-bit boundary inside the first task, then find a hit in a later task.
    wrapped = dict(query, base="ff" * 20, start=0, limit=2**22)
    expected = serial.request(wrapped)
    if expected["found"] is None or expected["tries"] <= WIDTH or parallel.request(wrapped) != expected:
        raise SystemExit("Parallel counter wraparound mismatch")
    return index, first, second


def fixture_key(file, b):
    for line in (FORMAL / "Tests" / file).read_text().splitlines():
        case = json.loads(line)
        if case["request"]["op"] == "keygen" and case["request"]["b"] == b:
            return case["expected"]["key"]
    raise SystemExit(f"no key at b = {b} in {file}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", choices=["fast", "fast-native"], default="fast")
    binary = FORMAL / ".lake/build/bin" / parser.parse_args().runner
    key = fixture_key("RetainedLevels.jsonl", 11)       # two blocks of 2^10 leaf indices
    small = fixture_key("SigningCorpus.jsonl", 3)       # one block of 2^3: c = min(CACHED, b) = 3
    message = bytes(range(0x21, 0x21 + 40)).hex()
    original = dict(op="sign", key=key, index=7, message=message)
    bounded = dict(original, op="signBounded", limit=2**32)
    # Synthetic variants exercise individual dependencies of the cached lower tree.
    new_seed = dict(key, seed="00" * 32)
    new_param = dict(new_seed, P="00" * 20)
    altered_upper = dict(key, upper=[])
    with (
        RunnerSession(binary) as ordinary,
        RunnerSession(binary, "--cache-block") as cached,
        RunnerSession(binary, "--parallel") as parallel,
        RunnerSession(binary, "--parallel", "--cache-block") as parallel_cached,
    ):
        index, first, second = check_search(ordinary, parallel)
        tries = ordinary.request(bounded)["tries"]
        requests = [
            # Exercise the bounded path on a miss before requesting the same block with the full budget.
            ("cold exhaustion", dict(bounded, limit=tries - 1)),
            ("cold", original),
            ("exhaustion", dict(bounded, index=8, limit=0)),
            ("different block exhaustion", dict(bounded, index=1024, limit=0)),
            ("invalid message", dict(original, message="")),
            ("out of range", dict(bounded, index=2048)),
            ("far out of range", dict(bounded, index=2**32)),
            ("warm", dict(bounded, index=8)),
            ("changed upper levels", dict(original, index=9, key=altered_upper)),
            ("last leaf in block", dict(bounded, index=1023)),
            ("next block", dict(original, index=1024)),
            ("changed seed", dict(bounded, index=1025, key=new_seed)),
            ("changed parameter", dict(original, index=1026, key=new_param)),
            ("short seed", dict(bounded, index=1027, key=dict(key, seed=key["seed"][:-2]))),
            ("exact budget", dict(bounded, limit=tries)),
            ("small key", dict(original, index=5, key=small)),
            ("small key last leaf", dict(bounded, index=7, key=small)),
            ("small key out of range", dict(bounded, index=8, key=small)),
            ("return to original block", dict(bounded, index=10)),
        ]
        for b in (3, 9, 10, 11):
            request = dict(op="keygen", b=b, seed=key["seed"])
            if ordinary.request(request) != parallel.request(request):
                raise SystemExit(f"Key generation mismatch at b = {b}")
        for name, request in requests:
            expected = ordinary.request(request)
            for session in (cached, parallel, parallel_cached):
                if session.request(request) != expected:
                    raise SystemExit(f"{name} {session.args}: signature or attempt count differs")
            signature = expected["signature"] if isinstance(expected, dict) else expected
            failure = name.endswith("exhaustion") or name == "invalid message" or "out of range" in name
            if (signature is None) != failure:
                raise SystemExit(f"{name}: unexpected signing outcome")
    print(f"Matched parallel searches (index {index}, hits {first} and {second}), keygen at b = 3 and 9–11 "
          f"and {len(requests)} signing requests in all four modes")


if __name__ == "__main__":
    main()
