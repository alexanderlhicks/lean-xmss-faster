#!/usr/bin/env python3
"""Compare serial and parallel XMSS runners across cache and block changes."""

import argparse
import json
from pathlib import Path
import sys

FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.session import RunnerSession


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
        ("cold", original),
        ("exhaustion", dict(bounded, index=8, limit=0)),
        ("invalid message", dict(original, message="")),
        ("out of range", dict(bounded, index=2**32)),
        ("warm", dict(bounded, index=8)),
        ("changed upper levels", dict(original, index=9, key=altered_upper)),
        ("last leaf in block", dict(bounded, index=1023)),
        ("next block", dict(original, index=1024)),
        ("changed seed", dict(bounded, index=1025, key=new_seed)),
        ("changed parameter", dict(original, index=1026, key=new_param)),
        ("return to original block", dict(bounded, index=10)),
    ]
    with (
        RunnerSession(binary) as ordinary,
        RunnerSession(binary, "--cache-block") as cached,
        RunnerSession(binary, "--parallel") as parallel,
        RunnerSession(binary, "--parallel", "--cache-block") as parallel_cached,
    ):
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
            failure = name in ("exhaustion", "invalid message", "out of range")
            if (signature is None) != failure:
                raise SystemExit(f"{name}: unexpected signing outcome")
    print(f"Matched keygen at heights 9–11 and {len(requests)} signing requests in all four modes")


if __name__ == "__main__":
    main()
