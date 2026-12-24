#!/usr/bin/env python3
"""Compare compiled verification replies, including input errors, in one JSONL session."""

import argparse
import json
from pathlib import Path
import subprocess

FORMAL = Path(__file__).resolve().parents[1]
BIN = FORMAL / ".lake/build/bin"


def cases():
    with (FORMAL / "Tests/VerificationCorpus.jsonl").open() as corpus:
        valid = next(row["request"] for row in map(json.loads, corpus)
                     if row["request"]["op"] == "verify" and row["expected"] is True)
    sig = valid["signature"]
    yield valid
    yield dict(valid, signature=sig.upper())
    yield dict(valid, signature="".join(c.upper() if i % 2 else c for i, c in enumerate(sig)))
    for field in ("pk", "message", "signature"):
        yield {key: value for key, value in valid.items() if key != field}
        for bad in (None, 42, False, [], {}, "", "0", "00", "x", "0g", "ZZ1", "00?"):
            yield {**valid, field: bad}
    # The shared decoder checks complete pairs before handling a lone character.
    # Preserve its first error even when UTF-8 byte length differs from character count.
    for bad in ("é", "é0", "0é", "0界", "界界", "😀a", "\x00", "\n", " ", "0x"):
        yield dict(valid, signature=bad + sig[2:])
        yield dict(valid, signature=sig[:-1] + bad)
        yield dict(valid, signature=sig + bad)
    for value in (sig[:-2], sig[:-1], sig + "0", sig + "00", sig + "zz1"):
        yield dict(valid, signature=value)
    yield dict(valid, pk="g0", message="0", signature=None)
    yield dict(valid, message="zz", signature="0")
    # Batches: empty, full groups, tails, order, and the first malformed row deciding the error.
    wrong = dict(valid, message="00" * (len(valid["message"]) // 2))
    for rows in ([], [valid], [valid] * 8, [valid, wrong] * 8, [wrong] + [valid] * 16, [valid] * 9 + [wrong] * 2,
                 [valid, dict(valid, signature="0g"), dict(valid, pk="x")],
                 [valid] * 8 + [dict(valid, message=None)], [42], None, "x"):
        yield {"op": "verifyMany", "requests": rows}
    yield {"op": "verifyMany"}
    yield valid  # The same session must still answer a valid request after errors.


def replies(binary, data, count):
    run = subprocess.run([BIN / binary], input=data, capture_output=True, check=True, timeout=60)
    lines = run.stdout.splitlines()
    if len(lines) != count:
        raise SystemExit(f"{binary} returned {len(lines)} replies for {count} requests")
    return [json.loads(line) for line in lines]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", choices=["fast", "fast-native"], default="fast")
    args = parser.parse_args()
    requests = list(cases())
    data = b"".join((json.dumps(req, ensure_ascii=False) + "\n").encode() for req in requests)
    expected = replies("ref", data, len(requests))
    actual = replies(args.runner, data, len(requests))
    for i, (ref, fast) in enumerate(zip(expected, actual, strict=True)):
        if fast != ref or (i in (0, 1, 2, len(requests) - 1) and fast != {"ok": True}):
            raise SystemExit(f"verification request {i}: ref={ref!r}, {args.runner}={fast!r}")
    print(f"{args.runner}: {len(actual)} verification replies match ref, including input errors")


if __name__ == "__main__":
    main()
