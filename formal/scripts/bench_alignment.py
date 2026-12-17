#!/usr/bin/env python3
"""Measure Keccak function placement with the same Lean objects on Linux x86-64."""

import argparse
import filecmp
import os
from pathlib import Path
import platform
import random
import re
from statistics import median
import subprocess
import sys
import tarfile
import tempfile


BIN = Path(".lake/build/bin")
PREFIX = "lp_hashsigTools_FastKeccak_"
SCALAR = PREFIX + "fourRounds"
CONTROL = "00-00"
METRICS = ("scalar", "eight-way", "buffered", "batch")


def capture(tmp, toolchain, native):
    """Ask LLD to retain the link inputs before the native builder cleans up."""
    subprocess.run(["lake", "build", "fast", "benchVerify"], check=True)
    env = dict(os.environ, LLD_REPRODUCE=str(tmp / "link.tar"))
    if native:
        env["PYTHONPATH"] = "vendor/hashsig-tools/python"
        # The helper links benchVerify-native last.
        subprocess.run([sys.executable, "-m", "hashsig_tools.native", "--bench"], check=True, env=env)
        return BIN / "benchVerify-native"
    subprocess.run([toolchain / "clang", "-o", tmp / "capture", f"@{BIN}/benchVerify.rsp"],
                   check=True, env=env)
    return BIN / "benchVerify"


def functions(binary):
    """Keep local as well as exported function symbols, including duplicate names."""
    output = subprocess.check_output(["readelf", "-Ws", binary], text=True)
    symbols = {}
    for line in output.splitlines():
        if " FUNC " in line:
            fields = line.split()
            if fields[6] != "UND":
                symbols.setdefault(fields[7], []).append((int(fields[1], 16), int(fields[2], 0)))
    return {name: sorted(values) for name, values in symbols.items()}


def variants(tmp, toolchain, stock):
    with tarfile.open(tmp / "link.tar") as archive:
        archive.extractall(tmp, filter="data")
    work = tmp / "link"

    def link(name, *flags):
        subprocess.run([toolchain / "ld.lld", "@response.txt", *flags, "-o", name],
                       cwd=work, check=True)
        return work / name

    # Catch a stale build, a different last link, or any change to the replay.
    if not filecmp.cmp(stock, link("stock"), shallow=False):
        raise RuntimeError("LLD replay differs from the benchmark executable")
    original = functions(stock)
    # Raising the native inlining threshold fuses pairs into eight rounds.
    wide = max((PREFIX + "Eight_" + n for n in ("pairRounds", "eightRounds")),
               key=lambda n: original.get(n, [(0, 0)])[0][1])
    targets = (SCALAR, wide)
    print("Stock offsets:", *(f"{name}={original[name][0][0] % 64}" for name in targets), flush=True)
    builds = {"stock": stock}
    fixed = None
    for scalar, vector in [(0, 0), (16, 0), (32, 0), (48, 0), (0, 16), (0, 32), (0, 48)]:
        label = f"{scalar:02}-{vector:02}"
        # Reserve the same number of bytes before and after each body combined.
        lines = ["SECTIONS { .rounds : ALIGN(64) {"]
        for name, offset in zip(targets, (scalar, vector)):
            lines.append(f". += {offset}; *(.text.{name}) . += {48-offset}; . = ALIGN(64);")
        lines.append("} } INSERT BEFORE .text;")
        (work / "layout.ld").write_text("\n".join(lines))
        builds[label] = link(label, "-T", "layout.ld")
        symbols = functions(builds[label])
        for name, offset in zip(targets, (scalar, vector)):
            (address, size), = symbols.pop(name)
            if address % 64 != offset or size != original[name][0][1]:
                raise RuntimeError(f"unexpected address or size for {name} in {label}")
            symbols[name] = [(address - offset, size)]
        if fixed is not None and symbols != fixed:
            raise RuntimeError(f"other function addresses or sizes changed in {label}")
        fixed = symbols
    return builds


def measure(builds, fixture, cores, pairs):
    samples = {key: [] for key in builds}
    for i in range(pairs):
        cpu = cores[i % len(cores)]
        os.sched_setaffinity(0, {cpu})
        order = list(builds)
        random.Random(i).shuffle(order)
        for sequence in (order, reversed(order)):
            for label in sequence:
                out = subprocess.check_output([builds[label], "--alignment", fixture], text=True)
                values = [float(re.search(rf"{metric} ([0-9.]+)", out)[1]) for metric in METRICS]
                samples[label].append(values)
                print("sample", i, cpu, label, *values, flush=True)
    print("Offsets are scalar-eight in bytes. Stock has its original layout.")
    print("layout metric median_us median_saving_pct faster_runs total_runs")
    for label, rows in samples.items():
        for j, metric in enumerate(METRICS):
            savings = [100 * (1 - row[j] / ref[j]) for row, ref in zip(rows, samples[CONTROL])]
            print(label, metric, f"{median(row[j] for row in rows):.6f}", f"{median(savings):.2f}",
                  sum(x > 0 for x in savings), len(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--native", action="store_true", help="rebuild with the native helper")
    parser.add_argument("--cores", type=int, nargs="+", help="allowed CPU numbers to rotate through")
    parser.add_argument("--pairs", type=int, default=8, help="forward/reverse runs per layout")
    args = parser.parse_args()
    if sys.platform != "linux" or platform.machine() != "x86_64":
        parser.error("this experiment needs Linux x86-64 with ELF function sections")
    allowed = os.sched_getaffinity(0)
    cores = args.cores or [min(allowed)]
    if not args.fixture.is_file() or args.pairs < 1 or not set(cores) <= allowed:
        parser.error("check the fixture path, pair count and CPU affinity")
    toolchain = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder).resolve()
        stock = capture(tmp, toolchain, args.native)
        measure(variants(tmp, toolchain, stock), args.fixture, cores, args.pairs)


if __name__ == "__main__":
    main()
