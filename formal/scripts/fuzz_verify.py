#!/usr/bin/env python3
"""Compare seeded XMSS mutations and record the actual reference exits."""

from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

FORMAL = Path(__file__).resolve().parents[1]
EVM = FORMAL.parent / "evm"
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.campaign import batches, load_native_verifier, mutate_bytes, run_campaign
from hashsig_tools.session import RunnerSession

from pyxmss import MSG_LEN, N, SIG, T, V, xmss

FIELDS = ("pk", "message", "signature")
BRANCHES = ("pkLength", "messageLength", "signatureLength", "digits", "root", "accept")
CHAINS = 4 + N                      # the signature: leaf index (4 bytes), randomizer, chain values, path
PATH = CHAINS + V * N
CACHE_DEPTH = 10
LOW_PATH_END = PATH + CACHE_DEPTH * N
RANGES = {
    "pkLength": ("pk", None, None),
    "messageLength": ("message", None, None),
    "signatureLength": ("signature", None, None),
    "pkSeed": ("pk", 0, N),
    "pkRoot": ("pk", N, 2 * N),
    "message": ("message", 0, MSG_LEN),
    "leafIndex": ("signature", 0, 4),
    "randomizer": ("signature", 4, CHAINS),
    "wotsChains": ("signature", CHAINS, PATH),
    "pathLow": ("signature", PATH, LOW_PATH_END),
    "pathUpper": ("signature", LOW_PATH_END, SIG),
}


def regrinds(request):
    pk, message, signature = (bytes.fromhex(request[field]) for field in FIELDS)
    P, root = pk[:N], pk[N:]
    index, randomizer = int.from_bytes(signature[:4], "big"), signature[4:CHAINS]
    signed_digits = xmss.digits(P, root, index, message, randomizer)
    for kind, original in (("randomizerRegrind", randomizer), ("messageRegrind", message)):
        value = int.from_bytes(original, "big")
        modulus = 1 << (8 * len(original))
        change_randomizer = kind == "randomizerRegrind"
        for i in range(1, 1 << 24):
            candidate = ((value + i) % modulus).to_bytes(len(original), "big")
            digits = (xmss.digits(P, root, index, message, candidate) if change_randomizer
                      else xmss.digits(P, root, index, candidate, randomizer))
            if sum(digits) == T and digits != signed_digits:
                changed = ({"signature": (signature[:4] + candidate + signature[CHAINS:]).hex()}
                           if change_randomizer else {"message": candidate.hex()})
                yield kind, {**request, **changed}
                break
        else:
            raise ValueError(f"no valid different digits for {kind} at index {index}")
    for i in range(1, 1 << 24):
        other = (index + i) % (1 << 32)
        digits = xmss.digits(P, root, other, message, randomizer)
        if sum(digits) == T and digits != signed_digits:
            yield "leafIndexRegrind", {**request, "signature": (other.to_bytes(4, "big") + signature[4:]).hex()}
            break
    else:
        raise ValueError(f"no valid different digits for another leaf index from {index}")


def regrind_rows(request):
    return list(regrinds(request))


def mutations(corpus, rng, count):
    bases = [row["request"] for row in corpus
             if row["request"]["op"] == "verify" and row["expected"] is True]
    if not bases:
        raise ValueError("the corpus needs a valid signature")
    # Each search takes seconds in Python and draws nothing from rng, so spreading them keeps the cases and order.
    with ProcessPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        for base, rows in zip(bases, pool.map(regrind_rows, bases), strict=True):
            yield "valid", base
            yield from rows
    kinds = list(RANGES)
    for i in range(count):
        if i % len(kinds) == 0:
            rng.shuffle(kinds)
        kind = kinds[i % len(kinds)]
        request = rng.choice(bases).copy()
        field, lo, hi = RANGES[kind]
        request[field] = mutate_bytes(bytes.fromhex(request[field]), lo, hi, rng).hex()
        yield kind, request


def execute(batch, library, binaries, fast_runner="fast"):
    leanvm = load_native_verifier(library, "lpq_xmss_verify") if library else None
    with RunnerSession(binaries / "ref") as ref, RunnerSession(binaries / fast_runner) as fast:
        results = []
        together = fast.request({"op": "verifyMany", "requests": [request for _, request in batch]})
        for (kind, request), batched in zip(batch, together, strict=True):
            trace = ref.request({**request, "op": "verifyTrace"})
            raw = [bytes.fromhex(request[field]) for field in FIELDS]
            answers = {"fast": fast.request(request), "fastBatch": batched, "python": xmss.verify(*raw)}
            if leanvm is not None:
                answers["leanVM"] = leanvm(*raw)
            results.append((kind, request, trace, answers))
        # Most mutations fail the length or digit check, and one early rejection makes verifyMany finish
        # its group of eight path by path. Batch the requests that reach the root on their own as well, so
        # that whole groups climb together, with accepted and rejected paths in every lane.
        climbing = [i for i, (_, _, trace, _) in enumerate(results) if trace["branch"] in ("root", "accept")]
        verdicts = fast.request({"op": "verifyMany", "requests": [batch[i][1] for i in climbing]})
        for i, verdict in zip(climbing, verdicts, strict=True):
            results[i][3]["fastClimb"] = verdict
    return results


class SolidityMismatch(RuntimeError):
    def __init__(self, index):
        super().__init__(f"the EVM verifier disagreed on case {index}")
        self.index = index


def check_solidity(rows):
    """Deploy evm/bytecode/leanxmss_initcode.hex and call it through ILeanXmss on every case. The
    verifier reverts on wrong argument lengths; the harness counts a revert as a rejection."""
    with tempfile.TemporaryDirectory(prefix="xmss-solidity-", dir=FORMAL / ".lake") as stage:
        root = Path(stage)
        for folder in ("src", "test", "cache"):
            (root / folder).mkdir()
        shutil.copyfile(EVM / "foundry.toml", root / "foundry.toml")
        shutil.copyfile(EVM / "src/ILeanXmss.sol", root / "src/ILeanXmss.sol")
        shutil.copyfile(FORMAL / "scripts/RunnerDifferential.t.sol", root / "test/RunnerDifferential.t.sol")
        initcode = bytes.fromhex((EVM / "bytecode/leanxmss_initcode.hex").read_text().strip().removeprefix("0x"))
        (root / "cache/initcode.bin").write_bytes(initcode)
        toml = root / "foundry.toml"
        toml.write_text(toml.read_text().replace('path = "./bytecode"', 'path = "./cache"'))
        with (root / "cache/differential.bin").open("wb") as stream:
            for row in rows:
                pk, message, signature = (bytes.fromhex(row["request"][field]) for field in FIELDS)
                stream.write(int(row["expected"]).to_bytes(32, "big") + len(pk).to_bytes(32, "big") +
                             len(message).to_bytes(32, "big") + len(signature).to_bytes(32, "big"))
                stream.write(pk + message + signature)
        run = subprocess.run(["forge", "test", "--offline", "--color", "never"], cwd=root,
                             capture_output=True, text=True, timeout=600)
        if run.returncode:
            match = re.search(r"Disagreement\((\d+)\)", run.stdout + run.stderr)
            if match:
                raise SolidityMismatch(int(match.group(1)))
            raise RuntimeError(run.stdout + run.stderr)


def solidity_batch(rows):
    try:
        check_solidity(rows)
    except SolidityMismatch as failure:
        row = rows[failure.index]
        yield {**row, "actual": {"solidity": not row["expected"]}}
        yield from solidity_batch(rows[:failure.index] + rows[failure.index + 1:])


def solidity_disagreements(rows):
    for batch in batches(rows, 512):
        yield from solidity_batch(batch)


def main():
    run_campaign(
        description=__doc__, formal=FORMAL, corpus="VerificationCorpus.jsonl",
        mutate=mutations, execute=execute, batch_size=256, branches=BRANCHES,
        coverage_min=len(RANGES) + 2,
        coverage_notes=["The authentication path is split below height 10 and from height 10 up.",
                        "Each regrind (randomizer, message or leaf index) keeps the digit sum and changes the digit vector."],
        expected_exit=lambda kind: "root" if kind.endswith("Regrind") else None,
        solidity_compatible=lambda request: True,
        solidity_disagreements=solidity_disagreements,
    )


if __name__ == "__main__":
    main()
