#!/usr/bin/env python3
"""Compare the files this repository shares with its sibling (lean-sphincs-faster / lean-xmss-faster).

    python3 scripts/compare_shared.py ../../lean-xmss-faster/formal

The two repositories carry the same packed Keccak-f and its proof, sponge and single-block code, runner
import policy and runner session. They differ only by the top namespace. A fix to one copy belongs in
both: this script lists the files whose text differs once the namespaces are set aside.
"""

from pathlib import Path
import re
import sys

SHARED = [
    "Scheme/Core/Shake.lean",
    "Fast/Keccak.lean", "Fast/SingleBlock.lean", "Fast/Nodes.lean",
    "Proof/Fast/Round.lean", "Proof/Fast/Keccak.lean", "Proof/Fast/Pack.lean", "Proof/Fast/SingleBlock.lean",
    "Runner/ImportPolicy.lean",
    "scripts/runner_session.py", "scripts/CheckFastImports.lean", "scripts/CheckReferenceImports.lean",
    "scripts/compare_shared.py",
]
NAMESPACE = re.compile(r"\bleanSphincs\b|\bleanXMSS\b")


def normalized(path):
    return NAMESPACE.sub("NS", path.read_text(encoding="utf-8")) if path.exists() else None


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    here, other = Path(__file__).resolve().parents[1], Path(sys.argv[1]).resolve()
    differing = []
    for name in SHARED:
        mine, theirs = normalized(here / name), normalized(other / name)
        if mine is None or theirs is None or mine != theirs:
            differing.append(name)
            print(f"{'missing' if mine is None or theirs is None else 'differs'}: {name}")
    print(f"{len(SHARED) - len(differing)} of {len(SHARED)} shared files agree")
    sys.exit(1 if differing else 0)


if __name__ == "__main__":
    main()
