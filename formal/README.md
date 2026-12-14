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
python3 scripts/check_runners.py Tests/VerificationCorpus.jsonl Tests/SigningCorpus.jsonl
```

Each executable reads one JSON request per line and writes one response. The protocol is the same
for both. `verify` takes hex fields `pk`, `message`, and `signature`, plus a numeric `index`.
`sign` takes a hex `message`, an `index`, and the decoded `key` object returned by keygen.
`keccak` and `shake` take hex `data`. SHAKE also takes the byte count `size`.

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
result, for arbitrary byte inputs and leaf indices.

### Verification benchmark

```sh
lake build benchVerify
taskset -c 0 .lake/build/bin/benchVerify Tests/VerificationCorpus.jsonl
```

Use a CPU available to the process. The report gives native reference and fast medians, the packed
permutation time, and separate clocks for the digest, chain endpoints, WOTS compression, and
authentication path. The fast measurements use the same phase functions as the runner.

On one pinned CPU, the low- and high-index fixtures took 0.57 and 0.58 ms in the fast runner
and 37.0 and 23.0 ms in the reference. The fast medians included 0.26–0.28 ms in chain recovery
and 0.15 ms in the authentication path, against 1.67 µs for one packed permutation.
The signing corpus took 1.27 seconds in the fast runner and 42.25 seconds in the reference. It
contains one valid pruned-key signature, one out-of-range signing request, and two reduced-tree
keygen cases.

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
