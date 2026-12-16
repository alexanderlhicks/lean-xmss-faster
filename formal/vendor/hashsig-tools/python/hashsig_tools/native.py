"""Build fast-native from a Lake build, targeting the local CPU for Keccak only."""

import argparse
from pathlib import Path
import platform
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="also link benchVerify-native")
    targets = ["fast", "benchVerify"] if parser.parse_args().bench else ["fast"]
    subprocess.run(["lake", "build", *targets], check=True)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    bindir = Path(".lake/build/bin")
    # Use Lake's exact dependency closure and link flags. Compile the same generated C,
    # without editing Lake's objects or affecting subsequent portable builds.
    args = (bindir / "fast.rsp").read_text().splitlines()
    kernel, = [arg for arg in args if arg.strip('"').endswith("/HashSigTools/Fast/Four.c.o.export")]
    source = Path(kernel.strip('"').removesuffix(".o.export"))
    arch = ["-march=native", "-mprefer-vector-width=256"] if platform.machine() == "x86_64" else ["-mcpu=native"]
    with tempfile.TemporaryDirectory(dir=bindir) as tmp:
        obj = Path(tmp) / "Four.o"
        subprocess.run(["leanc", "-c", str(source), "-o", str(obj), "-O3", "-DNDEBUG",
                        "-DLEAN_EXPORTING", "-fPIC", "-ffunction-sections", "-fdata-sections",
                        *arch, "-mllvm", "-slp-threshold=-1000",
                        "-mllvm", "-slp-recursion-max-depth=24"], check=True)
        for name in targets:
            args = (bindir / f"{name}.rsp").read_text().splitlines()
            args[args.index(kernel)] = f'"{obj}"'
            rsp = Path(tmp) / f"{name}-native.rsp"
            rsp.write_text("\n".join(args) + "\n")
            subprocess.run([prefix / "bin/clang", "-o", bindir / f"{name}-native", f"@{rsp}"], check=True)


if __name__ == "__main__":
    main()
