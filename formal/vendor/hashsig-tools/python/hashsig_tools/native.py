"""Build fast-native from a Lake build, targeting the local CPU for Keccak and WOTS kernels."""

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
    # Use Lake's exact dependency closure and link flags. Compile the same Lean sources,
    # without editing Lake's objects or affecting subsequent portable builds.
    x86 = platform.machine() == "x86_64"
    avx512 = x86 and "__AVX512F__" in subprocess.check_output(
        [prefix / "bin/clang", "-march=native", "-dM", "-E", "-x", "c", "-"], input="", text=True)
    # The scalar permutation benefits from native rotates and AND-NOT.
    # Forcing SLP across lanes of a single state adds expensive shuffles.
    widths = {"HashSigTools/Fast/Keccak": None, "HashSigTools/Fast/Four": 256,
              "HashSigTools/Fast/Eight": 512}
    # The same Lean proof covers both values of the chain batch option.
    options = {}
    if avx512:
        widths["HashSigTools/Fast/Chain8"] = 512
        # XMSS fuses two groups of Keccak rounds at each WOTS step boundary.
        # This module is absent from the SPHINCS link closure.
        widths["Fast/Chains3"] = 512
        options = {"Eight": "-Dcompiler.small=50000", "Chains3": "-Dcompiler.small=50000",
                   "Chain8": "-Dweak.hashsig.eightChains=true"}
    print("WOTS chain batches: eight-way (AVX-512, Chain8 re-elaborated with hashsig.eightChains)"
          if avx512 else "WOTS chain batches: four-way (no AVX-512)", flush=True)
    with tempfile.TemporaryDirectory(dir=bindir) as tmp:
        objects = {}
        for name in targets:
            args = (bindir / f"{name}.rsp").read_text().splitlines()
            for module, width in widths.items():
                kernel = module.rsplit("/", 1)[1]
                suffix = f"/{module}.c.o.export"
                matches = [arg for arg in args if arg.strip('"').endswith(suffix)]
                if not matches:
                    continue
                arg, = matches
                if arg not in objects:
                    source = Path(arg.strip('"').removesuffix(".o.export"))
                    obj = Path(tmp) / f"{kernel}.o"
                    flags = ["-march=native" if x86 else "-mcpu=native"]
                    # Avoid 512-bit zero stores at the end of permuteThree.
                    # Keep SLP tuning confined to parallel kernels.
                    if avx512 and kernel == "Keccak":
                        flags.append("-mprefer-vector-width=256")
                    if width is not None:
                        if x86:
                            flags.append(f"-mprefer-vector-width={width}")
                        # With the fused AVX-512 round body, depth 20 keeps the
                        # rotates full-width. Prioritizing shorter live ranges
                        # then reduces spills in Eight.eightRounds.
                        fused = avx512 and kernel == "Eight"
                        depth = 20 if fused else 24
                        flags.extend(["-mllvm", "-slp-threshold=-1000",
                                      "-mllvm", f"-slp-recursion-max-depth={depth}"])
                        if fused:
                            flags.extend(["-mllvm", "-greedy-reverse-local-assignment"])
                    if kernel in options:
                        # Keep Lake's module name, package and imports.
                        setup = source.with_suffix(".setup.json")
                        source = Path(tmp) / f"{kernel}.c"
                        lean = Path(f"{module}.lean")
                        if module.startswith("HashSigTools/"):
                            lean = Path(__file__).resolve().parents[2] / lean
                        subprocess.run([prefix / "bin/lean", f"--setup={setup}", options[kernel],
                                        "-c", source, lean], check=True)
                    subprocess.run(["leanc", "-c", str(source), "-o", str(obj), "-O3", "-DNDEBUG",
                                    "-DLEAN_EXPORTING", "-fPIC", "-ffunction-sections", "-fdata-sections",
                                    *flags], check=True)
                    objects[arg] = f'"{obj}"'
                args[args.index(arg)] = objects[arg]
            rsp = Path(tmp) / f"{name}-native.rsp"
            rsp.write_text("\n".join(args) + "\n")
            subprocess.run([prefix / "bin/clang", "-o", bindir / f"{name}-native", f"@{rsp}"], check=True)


if __name__ == "__main__":
    main()
