#!/usr/bin/env python3
"""Compare serial and parallel XMSS runners across cache and block changes."""

import argparse
import json
from pathlib import Path
import sys

FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession


def check_search(serial, parallel):
    for line in (FORMAL / "Tests/SigningSearches.jsonl").read_text().splitlines():
        case = json.loads(line)
        if parallel.request(case["request"]) != case["expected"]:
            raise SystemExit("Parallel search disagrees with SigningSearches.jsonl")

    # With these inputs the first two hits (108040, 113899) are in different
    # tasks of the second window. The lower counter must always win.
    first = 108040
    query = dict(op="randomizerTries", P="00" * 18, root="00" * 18, index=0,
                 message=bytes(range(36)).hex(), base="00" * 18)
    cases = [
        (first - 2047, 2049),     # last trial of a full task
        (first - 2048, 2049),     # hit in the caller's one-trial tail
        (first - 2048, 4096),     # first trial of the second task
        (first - 65536, 65536),   # exact exhaustion
        (first - 65536, 65537),   # first trial of the next window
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
    # Cross the 144-bit boundary inside the first task, then find a hit in a later task.
    wrapped = dict(query, index=1, base="ff" * 18, start=0, limit=32768)
    expected = serial.request(wrapped)
    if expected["tries"] != 14285 or parallel.request(wrapped) != expected:
        raise SystemExit("Parallel counter wraparound mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", choices=["fast", "fast-native"], default="fast")
    binary = FORMAL / ".lake/build/bin" / parser.parse_args().runner
    fixture = json.loads((FORMAL / "Tests/SigningCorpus.jsonl").read_text().splitlines()[0])
    original = fixture["request"]
    key = original["key"]
    # Synthetic variants exercise individual dependencies of the cached lower tree.
    new_seed = dict(key, seed="00" * 32)
    new_param = dict(new_seed, P="00" * 18)
    altered_upper = dict(key, upper=[])
    bounded = dict(original, op="signBounded", limit=2**32)
    requests = [
        # This fixture first succeeds at trial 79. Exercise the bounded path
        # on a miss before requesting the same block with the full budget.
        ("cold exhaustion", dict(bounded, limit=78)),
        ("cold", original),
        ("exhaustion", dict(bounded, index=8, limit=0)),
        ("different block exhaustion", dict(bounded, index=1024, limit=0)),
        ("invalid message", dict(original, message="")),
        ("out of range", dict(bounded, index=2**32)),
        ("warm", dict(bounded, index=8)),
        ("changed upper levels", dict(original, index=9, key=altered_upper)),
        ("last leaf in block", dict(bounded, index=1023)),
        ("next block", dict(original, index=1024)),
        ("changed seed", dict(bounded, index=1025, key=new_seed)),
        ("changed parameter", dict(original, index=1026, key=new_param)),
        ("short seed", dict(bounded, index=1027, key=dict(key, seed=key["seed"][:-2]))),
        ("exact budget miss", dict(bounded, limit=79)),
        ("return to original block", dict(bounded, index=10)),
    ]
    with (
        RunnerSession(binary) as ordinary,
        RunnerSession(binary, "--cache-block") as cached,
        RunnerSession(binary, "--parallel") as parallel,
        RunnerSession(binary, "--parallel", "--cache-block") as parallel_cached,
    ):
        check_search(ordinary, parallel)
        for height in (9, 10, 11):
            request = dict(op="keygenReduced", height=height, seed=key["seed"])
            if ordinary.request(request) != parallel.request(request):
                raise SystemExit(f"Key generation mismatch at height {height}")
        for name, request in requests:
            expected = fixture["expected"] if name == "cold" else ordinary.request(request)
            for session in (cached, parallel, parallel_cached):
                if session.request(request) != expected:
                    raise SystemExit(f"{name} {session.args}: signature or attempt count differs")
            signature = expected["signature"] if isinstance(expected, dict) else expected
            failure = name.endswith("exhaustion") or name in ("invalid message", "out of range")
            if (signature is None) != failure:
                raise SystemExit(f"{name}: unexpected signing outcome")
    print(f"Matched keygen at heights 9–11 and {len(requests)} signing requests in all four modes")


if __name__ == "__main__":
    main()
