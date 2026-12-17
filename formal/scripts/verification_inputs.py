#!/usr/bin/env python3
"""Emit the 24 XMSS verification benchmark inputs as JSONL."""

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
    parser.add_argument("--mutations", action="store_true",
                        help="also flip one bit in each WOTS value and each sibling in turn")
    args = parser.parse_args()
    os.chdir(FORMAL)  # The shared pruned fixture imports ../evm/xmss.py.
    pk, key = pruned_key()
    with RunnerSession(FORMAL / ".lake/build/bin/fast-native", "--cache-block") as runner:
        for index in range(24):
            fields = dict(index=index, message=MESSAGE.hex())
            signed = runner.request(dict(op="signBounded", key=key, limit=2**32, **fields))
            request = dict(op="verify", pk=pk.hex(), **fields, signature=signed["signature"])
            print(json.dumps(dict(request=request, expected=True)))
            if args.mutations:
                sig = bytearray.fromhex(request["signature"])
                # Skip the randomizer so each change still passes the digit check.
                mask = 1 << (index % 8)
                for offset in range(18 + index % 18, len(sig), 18):
                    sig[offset] ^= mask
                    bad = dict(request, signature=sig.hex())
                    print(json.dumps(dict(request=bad, expected=False)))
                    sig[offset] ^= mask


if __name__ == "__main__":
    main()
