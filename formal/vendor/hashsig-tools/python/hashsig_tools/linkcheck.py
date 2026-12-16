"""Check that Lake-built executables contain no code from archives outside the Lean toolchain.

Lake passes every dependency's `extern_lib` archive to the linker, whether or not the
executable uses it. The linker copies an archive member only to resolve an undefined symbol.
The runner import checks reject `@[extern]` in the runners' import graph, so nothing should
need these archives. This check confirms that no symbol any of them defines appears in the
executable.

From a consumer's formal directory:

    PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.linkcheck ref fast fast-native

`fast-native` is linked from `fast.rsp` with one object replaced, so it is checked against the
archives that `fast.rsp` names.
"""

import argparse
from pathlib import Path
import subprocess
import sys


def defined_symbols(path, extern_only=True):
    """Symbol names `path` defines. An executable can demote a global symbol to a local one."""
    flags = ["--defined-only", *(["--extern-only"] if extern_only else [])]
    output = subprocess.run(["nm", *flags, str(path)], check=True, capture_output=True, text=True).stdout
    return {fields[2] for fields in (line.split() for line in output.splitlines()) if len(fields) == 3}


def archives(rsp, toolchain):
    paths = [Path(arg.strip('"')) for arg in rsp.read_text().split()]
    return [p for p in paths if p.suffix == ".a" and not p.resolve().is_relative_to(toolchain)]


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("executables", nargs="+", help="names under .lake/build/bin")
    parser.add_argument("--bin", type=Path, default=Path(".lake/build/bin"))
    args = parser.parse_args()
    toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()).resolve()
    failures = 0
    for name in args.executables:
        binary = args.bin / name
        rsp = args.bin / f"{name.removesuffix('-native')}.rsp"
        linked = defined_symbols(binary, extern_only=False)
        foreign = archives(rsp, toolchain)
        defined, used = 0, []
        for archive in foreign:
            symbols = defined_symbols(archive)
            defined += len(symbols)
            shared = sorted(symbols & linked)
            if shared:
                used.append(archive)
                print(f"{name}: {len(shared)} symbols from {archive}, such as {shared[:5]}")
        failures += len(used)
        if not used:
            print(f"{name}: none of the {defined} symbols defined by the {len(foreign)} archives "
                  "outside the toolchain is in the executable")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
