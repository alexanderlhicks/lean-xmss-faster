#!/usr/bin/env python3
"""Check that Audit/Pin3b90ffe/ is the scheme at upstream commit 3b90ffe, word for word.

Each copy differs from its original only by a header comment, its imports of the other copies and the
namespace `leanXMSS.Audit3b90ffe`. This script undoes those three edits and compares the git blob ID of
the result with the original's, which anyone can read with `git rev-parse 3b90ffe:formal/Scheme/Spec.lean`.
The audited scheme reads no definition from `Proof/Generic/HashSignatures.lean`, so nothing of it is copied.
"""

import hashlib
from pathlib import Path
import re
import sys

FORMAL = Path(__file__).resolve().parents[1]
PIN = "3b90ffe"
ORIGINALS = {  # git blob IDs at the audit pin
    "Keccak": "0beadc3e48c6cc1d6976b796824e8a5068b16171",
    "Shake": "40f337e78c0a4342b8f966b09ae208d23b0e8d9e",
    "Spec": "734e16ab8ce4a59edf4925542acb6c601e98d5a9",
}
HEADER = re.compile(r"/-! Verbatim copy of `formal/Scheme/\w+\.lean` at audit pin `" + PIN + r"`.*?-/\n\n", re.S)


def original(text):
    text, headers = HEADER.subn("", text, count=1)
    if headers != 1:
        raise ValueError("missing the copy's header")
    text = text.replace(f"public import Audit.Pin{PIN}.", "public import Scheme.")
    return text.replace(f"leanXMSS.Audit{PIN}.", "leanXMSS.")


def blob_id(text):
    data = text.encode()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def main():
    failures = 0
    for name, expected in ORIGINALS.items():
        copy = FORMAL / f"Audit/Pin{PIN}/{name}.lean"
        actual = blob_id(original(copy.read_text(encoding="utf-8")))
        status = "ok" if actual == expected else f"differs ({actual})"
        print(f"{copy.relative_to(FORMAL)}: {PIN}:formal/Scheme/{name}.lean {expected} {status}")
        failures += actual != expected
    if failures:
        sys.exit("an audit copy is not the audited file")


if __name__ == "__main__":
    main()
