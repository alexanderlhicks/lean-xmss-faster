# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of leanXMSS. |
| [`Model/`](Model) | The random permutation model, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/Core/`](Scheme/Core) | The algorithms and the Keccak sponges. `Scheme/Spec.lean` instantiates them with the permutation oracle. |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `security` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random permutation
  model, at 143 bits. The adversary chooses the leaf index of each signing request; a run that requests one leaf
  index twice is a loss. See below for nuances on the bit-security notion.
- `correctness` (`Statements/Correctness.lean`): for a seed, a leaf index and a message, the signer returns a valid
  signature, except with negligible probability.

### Performance

- `fixedCosts` (`Statements/Costs.lean`): worst-case costs of key generation and of verification.
- `signingCost` (`Statements/Costs.lean`): worst-case cost of signing a message at a leaf index that an adversary
  chooses, except with negligible probability.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition is their *Definition 5*.

Our SUF-CMA proof uses their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the random permutation
oracle (`π` and `π⁻¹`), and also the 112 calls to `π` that are needed to verify the forgery (see `QueryKind`). In their
most conservative mode, `{q_H}`, our bound becomes `(q + 112) / 2^143`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXMSS.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the Lean known answers in `Tests/`. The signing
known answer that rebuilds 1,024 one-time keys runs in the native corpus replay.

## Native runners

```sh
lake build ref fast Runner.ImportPolicy
lake env lean scripts/CheckReferenceImports.lean
lake env lean scripts/CheckFastImports.lean
python3 scripts/check_runners.py Tests/VerificationCorpus.jsonl Tests/SigningCorpus.jsonl Tests/SigningSearches.jsonl
```

Each executable reads one JSON request per line and writes one response. Both accept the same verification and signing requests.
`verify` takes hex fields `pk`, `message`, and `signature`, plus a numeric `index`.
`sign` takes a hex `message`, an `index`, and the decoded `key` object returned by keygen.
`keccak` and `shake` take hex `data`. SHAKE also takes the byte count `size`.

`signBounded` takes the same fields as `sign` plus a numeric `limit`. It returns an object
with `signature` (hex or null) and `tries`. Invalid messages and leaf indices return zero
tries. `randomizerTries` takes hex `P`, `root`, `message`, and `base` (big-endian), plus
numeric `index`, `limit`, and `start`. It returns `found` (randomizer and digits, or null) and
`tries`. The [search fixtures](Tests/SigningSearches.jsonl) cover zero attempts, exhaustion just
below the first match, success at the first matching attempt, nonzero starts, and wraparound.
The theorem for `signTriesWith` covers every limit, cache depth, tree height, and leaf bound.

`keygen` with a hex `seed` computes the full tree over 2³² leaves. The formal bound is over
one trillion Keccak-f calls, so the corpus exercises reduced-tree keygen with `keygenReduced`.
That operation takes `height` and `seed` and uses the full scheme's key derivation with a smaller
tree. The keygen refinement covers every leaf count, tree height, and cache depth through the
same functions the runners call. The signing fixture independently comes from the pruned 1,024-leaf Python key and matches
the audited low-index signature.

The [reference text](Scheme/Core/Reference.lean) depends only on Init. The reference executable
uses that text with readable Keccak-f. The fast executable uses a proved packed permutation,
fixed-size chains and parent hashes, and array-backed Merkle levels. The import checks walk both
transitive closures and reject project-level compiler overrides, with a narrow exception
for Lean's generated constructor index in the reference core.

[The implementation theorems](Statements/Implementation.lean) connect the fast runner operations
to the oracle spec specialized to Keccak-f. The forward handler returns an error on an inverse or
coin query. The theorems show that the scheme operations always return the corresponding successful
result, for arbitrary byte inputs and leaf indices. Three structural theorems classify all
queries of keygen, sign, and verify as forward queries, for every possible oracle answer.

### Differential campaign

The generator cycles through key and message fields, the randomizer, WOTS chains, both parts of
the authentication path, and the leaf index. The checked-in corpus includes the last legal index
as a valid control. The generator adds explicit requests at `2^32` and `2^32 + 1`. The reference runner's `verifyTrace` operation
classifies the exit from the input checks and the observed hash calls. The campaign checks all
six reject exits and writes a [region-by-exit table](Tests/VerificationCoverage.md).

The command below uses PyCryptodome for the Python verifier's Keccak-256 and Foundry with solc
0.8.39 for Solidity. It uses the x86-64 Linux archive of
[leanVM bindings v0.23.0](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0).
The leanVM adapter prefixes the leaf index as four little-endian bytes. Both external ABIs
require a 32-bit index, and the typed Solidity ABI also requires a 36-byte key and message.

```sh
lake build ref fast
gh release download bindings-v0.23.0 --repo leanEthereum/leanVM \
  --pattern lean-pq-zig-0.23.0.tar.gz --dir .lake
(cd .lake && echo '1d7e10968c1371f201dfe49d6bcb027bf1f64468c997297dd0c20bcfa272cea7  lean-pq-zig-0.23.0.tar.gz' | sha256sum -c -)
tar -xzf .lake/lean-pq-zig-0.23.0.tar.gz -C .lake
cc -shared -Wl,-u,lpq_xmss_verify -o .lake/libleanvm-xmss.so \
  .lake/lean-pq-zig-0.23.0/native/x86_64-linux-gnu/liblean_pq_native.a -ldl -lpthread -lm
python3 scripts/fuzz_verify.py --seed 829 --mutations 32768 --workers 8 \
  --leanvm .lake/libleanvm-xmss.so --solidity --coverage-table Tests/VerificationCoverage.md
```

Seed 829 exercised 32,772 cases with no disagreements. Fast Lean and Python each checked
32,772 cases, leanVM checked 30,039, and Solidity checked 24,579. The campaign saves disagreements
to `.lake/verify-mismatches.jsonl`. Pass `--replay` with that file and a separate
`--mismatches` output to reproduce them.

### Verification benchmark

```sh
lake build benchVerify
taskset -c 0 .lake/build/bin/benchVerify Tests/VerificationCorpus.jsonl --check
```

Use an idle CPU available to the process. The report gives native reference and fast medians, the
packed permutation time, and separate clocks for the digest, chain endpoints, WOTS compression,
and authentication path. The fast measurements use the same phase functions as the runner.

A valid verification uses 112 permutations. The digest takes one, WOTS chains take 69,
WOTS compression takes ten, and Merkle parents take 32. Three runs on one pinned CPU
gave the following ranges of medians.

| Leaf index | Reference (ms) | Fast (µs) | Digest (µs) | WOTS chains (µs) | WOTS compression (µs) | Path (µs) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 16.41–17.15 | 495–533 | 18.1–18.9 | 227–256 | 92.9–102.0 | 127–140 |
| 4,294,967,295 | 16.41–17.45 | 487–556 | 17.9–24.6 | 225–261 | 90.3–103.6 | 129–155 |

The packed permutation took 0.84–0.95 µs. Full verification took 4.79–5.38× the
112-permutation floor. The regression guard allows seven times the measured floor on an
idle pinned core. Hosted CI runs the proofs, import guards, and corpus replays.

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
