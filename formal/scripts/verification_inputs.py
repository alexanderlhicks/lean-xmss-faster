#!/usr/bin/env python3
"""Emit XMSS verification benchmark inputs as JSONL (24 by default)."""

import argparse
import json
import os
from pathlib import Path
import sys

FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.benchmark import MESSAGE, pruned_key
from hashsig_tools.session import RunnerSession


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=24,
                        help="number of consecutive leaves from the disposable key (1 to 1024)")
    parser.add_argument("--mutations", action="store_true",
                        help="also flip one bit in each WOTS value and each sibling in turn")
    args = parser.parse_args()
    if not 1 <= args.count <= 1024:
        parser.error("--count must be between 1 and 1024")
    os.chdir(FORMAL)  # The shared pruned fixture imports ../evm/xmss.py.
    pk, key = pruned_key()
    with RunnerSession(FORMAL / ".lake/build/bin/fast-native", "--cache-block") as runner:
        for index in range(args.count):
            fields = dict(index=index, message=MESSAGE.hex())
            signed = runner.request(dict(op="signBounded", key=key, limit=2**32, **fields))
            request = dict(op="verify", pk=pk.hex(), message=MESSAGE.hex(), signature=signed["signature"])
            print(json.dumps(dict(request=request, expected=True)))
            if args.mutations:
                sig = bytearray.fromhex(request["signature"])
                # Skip the leaf index and the randomizer so each change still passes the digit check.
                mask = 1 << (index % 8)
                for offset in range(24 + index % 20, len(sig), 20):
                    sig[offset] ^= mask
                    bad = dict(request, signature=sig.hex())
                    print(json.dumps(dict(request=bad, expected=False)))
                    sig[offset] ^= mask


if __name__ == "__main__":
    main()
