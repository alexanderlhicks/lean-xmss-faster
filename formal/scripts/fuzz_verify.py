#!/usr/bin/env python3
"""Compare seeded XMSS mutations and record the actual reference exits."""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from Crypto.Hash import keccak

FORMAL = Path(__file__).resolve().parents[1]
EVM = FORMAL.parent / "evm"
sys.path.insert(0, str(FORMAL / "vendor/hashsig-tools/python"))
from hashsig_tools.campaign import batches, load_native_verifier, mutate_bytes, run_campaign
from hashsig_tools.session import RunnerSession

sys.path.insert(0, str(EVM))
import xmss

FIELDS = ("pk", "message", "signature")
BRANCHES = ("pkLength", "index", "messageLength", "signatureLength", "digits", "root", "accept")
INDEX_LIMIT = 1 << xmss.H
CHAINS_END = (1 + xmss.V) * xmss.N
CACHE_DEPTH = 10
LOW_PATH_END = CHAINS_END + CACHE_DEPTH * xmss.N
RANGES = {
    "pkLength": ("pk", None, None),
    "messageLength": ("message", None, None),
    "signatureLength": ("signature", None, None),
    "pkRoot": ("pk", 0, xmss.N),
    "pkSeed": ("pk", xmss.N, 2 * xmss.N),
    "message": ("message", 0, xmss.MSG_LEN),
    "randomizer": ("signature", 0, xmss.N),
    "wotsChains": ("signature", xmss.N, CHAINS_END),
    "pathLow": ("signature", CHAINS_END, LOW_PATH_END),
    "pathUpper": ("signature", LOW_PATH_END, xmss.SIG),
}


def keccak256(data):
    return keccak.new(digest_bits=256, data=data).digest()


def regrinds(request):
    pk, message, signature = (bytes.fromhex(request[field]) for field in FIELDS)
    root, P = pk[:xmss.N], pk[xmss.N:]
    randomizer = signature[:xmss.N]
    index = request["index"]
    signed_digits = xmss.digits(P, root, index, message, randomizer)
    for kind, original in (("randomizerRegrind", randomizer), ("messageRegrind", message)):
        value = int.from_bytes(original, "big")
        modulus = 1 << (8 * len(original))
        change_randomizer = kind == "randomizerRegrind"
        for i in range(1, 1 << 24):
            candidate = ((value + i) % modulus).to_bytes(len(original), "big")
            digits = (xmss.digits(P, root, index, message, candidate) if change_randomizer
                      else xmss.digits(P, root, index, candidate, randomizer))
            if sum(digits) == xmss.T and digits != signed_digits:
                changed = ({"signature": (candidate + signature[xmss.N:]).hex()} if change_randomizer
                           else {"message": candidate.hex()})
                yield kind, {**request, **changed}
                break
        else:
            raise ValueError(f"no valid different digits for {kind} at index {index}")


def mutations(corpus, rng, count):
    bases = [row["request"] for row in corpus
             if row["request"]["op"] == "verify" and row["expected"] is True]
    if not bases:
        raise ValueError("the corpus needs a valid signature")
    for base in bases:
        yield "valid", base
        yield from regrinds(base)
    yield "indexAtLimit", {**bases[0], "index": INDEX_LIMIT}
    yield "indexPastLimit", {**bases[0], "index": INDEX_LIMIT + 1}
    kinds = [*RANGES, "indexInRange", "indexOutOfRange"]
    for i in range(count):
        if i % len(kinds) == 0:
            rng.shuffle(kinds)
        kind = kinds[i % len(kinds)]
        request = rng.choice(bases).copy()
        if kind == "indexInRange":
            request["index"] ^= 1 << rng.randrange(xmss.H)
        elif kind == "indexOutOfRange":
            request["index"] = INDEX_LIMIT + rng.randrange(2, 1 << rng.randint(2, 32))
        else:
            field, lo, hi = RANGES[kind]
            request[field] = mutate_bytes(bytes.fromhex(request[field]), lo, hi, rng).hex()
        yield kind, request


def execute(batch, library, binaries, fast_runner="fast"):
    xmss.keccak256 = keccak256
    leanvm = load_native_verifier(library, "lpq_xmss_verify") if library else None
    with RunnerSession(binaries / "ref") as ref, RunnerSession(binaries / fast_runner) as fast:
        results = []
        for kind, request in batch:
            trace = ref.request({**request, "op": "verifyTrace"})
            pk, message, signature = (bytes.fromhex(request[field]) for field in FIELDS)
            index = request["index"]
            answers = {"fast": fast.request(request), "python": xmss.verify(pk, index, message, signature)}
            if leanvm is not None and index < INDEX_LIMIT:
                # The binding prefixes the index to the signature as a little-endian uint32.
                answers["leanVM"] = leanvm(pk, message, index.to_bytes(4, "little") + signature)
            results.append((kind, request, trace, answers))
    return results


def solidity_disagreements(cases):
    if not cases:
        return
    with tempfile.TemporaryDirectory(prefix="xmss-solidity-", dir=FORMAL / ".lake") as stage:
        root = Path(stage)
        for folder in ("src", "test", "cache"):
            (root / folder).mkdir()
        shutil.copyfile(EVM / "foundry.toml", root / "foundry.toml")
        shutil.copyfile(EVM / "src/LeanXmss.sol", root / "src/LeanXmss.sol")
        shutil.copyfile(FORMAL / "scripts/RunnerDifferential.t.sol", root / "test/RunnerDifferential.t.sol")
        for batch in batches(cases, 512):
            with (root / "cache/differential.bin").open("wb") as stream:
                for row in batch:
                    request = row["request"]
                    pk, message, sig = (bytes.fromhex(request[field]) for field in FIELDS)
                    stream.write(pk[:xmss.N].ljust(32, b"\0") + pk[xmss.N:].ljust(32, b"\0"))
                    stream.write(request["index"].to_bytes(32, "big"))
                    stream.write(message[:32] + message[32:].ljust(32, b"\0"))
                    stream.write(int(row["expected"]).to_bytes(32, "big") + len(sig).to_bytes(32, "big") + sig)
            run = subprocess.run(["forge", "test", "--offline", "--color", "never", "-vv"],
                                 cwd=root, capture_output=True, text=True, timeout=300)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            for i in re.findall(r"^\s*XMSS_DIFFERENTIAL_MISMATCH: (\d+)\s*$", run.stdout, flags=re.M):
                row = batch[int(i)]
                yield {**row, "actual": {"solidity": not row["expected"]}}


def main():
    xmss.keccak256 = keccak256
    run_campaign(
        description=__doc__, formal=FORMAL, corpus="VerificationCorpus.jsonl",
        mutate=mutations, execute=execute, batch_size=256, branches=BRANCHES,
        coverage_min=len(RANGES) + 2,
        coverage_notes=["The authentication path is split below height 10 and from height 10 up.",
                        "Each regrind keeps the digit sum and changes the digit vector."],
        expected_exit=lambda kind: "root" if kind.endswith("Regrind") else None,
        solidity_compatible=lambda request: (request["index"] < INDEX_LIMIT
            and len(request["pk"]) == 4 * xmss.N and len(request["message"]) == 2 * xmss.MSG_LEN),
        solidity_disagreements=solidity_disagreements,
    )


if __name__ == "__main__":
    main()
