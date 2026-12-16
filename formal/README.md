# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of leanXMSS. |
| [`Model/`](Model) | The random permutation model, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/Core/`](Scheme/Core) | The algorithms and the Keccak sponges. `Scheme/Spec.lean` instantiates them with the permutation oracle. |
| [`Audit/`](Audit) | The scheme as the audit of `8bb05c9` reviewed it, word for word, and the proof that `Scheme/` computes the same. See [AUDIT-DELTA.md](AUDIT-DELTA.md). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

[MAINTENANCE.md](MAINTENANCE.md) lists what each check guarantees, where it runs, and the rules for changing
the reference.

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

`python3 scripts/check_audit_copy.py` checks that `Audit/Pin8bb05c9/` is the audited text.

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
fixed-size chains and parent hashes, and array-backed Merkle levels. The signer's randomizer search packs the
122-byte digest input once and, for each try, writes the randomizer into three lanes, permutes, and
sums the digits from the digest lanes (`Fast/Search.lean`, proved equal to the reference's `digits` in
`Proof/Fast/Search.lean`). A try costs about 2 µs instead of 27 µs. The import checks walk both
transitive closures and reject project-level compiler overrides, with a narrow exception
for Lean's generated constructor index in the reference core.

[The implementation theorems](Statements/Implementation.lean) connect the fast runner operations
to the oracle spec specialized to Keccak-f. The forward handler returns an error on an inverse or
coin query. The theorems show that the scheme operations always return the corresponding successful
result, for arbitrary byte inputs and leaf indices. Three structural theorems classify all
queries of keygen, sign, and verify as forward queries, for every possible oracle answer.

### Differential campaign

The campaign has two stages. `scripts/fuzz_sign.py` compares key generation and signing. A full key
hashes 2^32 one-time keys, so the campaign compares three things:

- **Pruned keys.** Each key covers one or two aligned 1,024-leaf blocks, built both by `evm/xmss.py`'s
  `keygen_range` and by leanVM's `lpq_xmss_secret_key_from_seed_pruned`. P binds the range, and
  surrogates stand in for the subtrees outside it. Python and leanVM must return the same public key.
- **Reduced trees.** The specification's key generation (`keygenReduced`) must agree with Python's
  tree of the same height.
- **Signatures.** Python, leanVM and fast Lean must return the same signatures and refusals. The
  native reference runner repeats a subset. For a range made of whole blocks, the specification's
  signer reads exactly the pruned signer's path, so the Lean runners sign with the Python key's stored
  levels.

The first key starts at index 0 and the second ends at the top of the index space. Their seeds are
all-zero and all-`ff`. The first key also signs wrong-length messages and indices outside its range
or at 2^32. Every fresh signature must then pass all four verifiers.

`scripts/fuzz_verify.py` mutates valid signatures, keys and messages. It cycles through the key and
message fields, the randomizer, the WOTS chains, both parts of the authentication path, and the leaf
index. `--extra-corpus` adds the fresh signatures from the first stage as fixtures. The checked-in
corpus includes the last legal index as a valid control, and the generator adds explicit requests
at `2^32` and `2^32 + 1`.

A regrind mutation replaces the randomizer or the message by another whose digest digits also sum to
T. The digit check passes, the chains then run from the wrong positions, and only the final root
comparison can reject. The reference runner's `verifyTrace` operation classifies the exit from the
input checks and the observed hash calls. The campaign checks all six reject exits and writes a
[region-by-exit table](Tests/VerificationCoverage.md).

The commands below need:

- PyCryptodome, for the Python implementation's Keccak-256;
- Foundry with solc 0.8.39, for the Solidity comparison;
- the x86-64 Linux archive of
  [leanVM bindings v0.23.0](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0).

leanVM's signature is the leaf index in four little-endian bytes followed by the 1,890-byte
signature. The adapters check and add that prefix. Both external ABIs require a 32-bit index, and
the typed Solidity ABI also requires a 36-byte key and message.

```sh
lake build ref fast
gh release download bindings-v0.23.0 --repo leanEthereum/leanVM \
  --pattern lean-pq-zig-0.23.0.tar.gz --dir .lake
(cd .lake && echo '1d7e10968c1371f201dfe49d6bcb027bf1f64468c997297dd0c20bcfa272cea7  lean-pq-zig-0.23.0.tar.gz' | sha256sum -c -)
tar -xzf .lake/lean-pq-zig-0.23.0.tar.gz -C .lake
cc -shared -Wl,--whole-archive .lake/lean-pq-zig-0.23.0/native/x86_64-linux-gnu/liblean_pq_native.a \
  -Wl,--no-whole-archive -ldl -lpthread -lm -o .lake/libleanvm.so
python3 scripts/fuzz_sign.py --seed 20261215 --keys 8 --messages 6 --heights 0 3 7 10 \
  --reference-messages 1 --workers 4 --leanvm .lake/libleanvm.so \
  --emit-valid .lake/campaign/fresh-valid.jsonl --report Tests/SigningCampaign.md
python3 scripts/fuzz_verify.py --seed 829 --mutations 16384 --regrinds 64 --workers 4 \
  --extra-corpus .lake/campaign/fresh-valid.jsonl --leanvm .lake/libleanvm.so --solidity \
  --coverage-table Tests/VerificationCoverage.md
```

Each stage appends disagreements to a mismatch file under `.lake`. Pass `fuzz_verify.py --replay` with
that file and a separate `--mismatches` output to reproduce them.

Seed 20261215 of the signing stage found no disagreements:

- eight pruned public keys from Python and leanVM;
- four reduced-tree keys;
- 53 signing requests, compared across 28 fast-Lean, 52 leanVM and 4 reference-runner outputs;
- 48 fresh signatures, accepted by all four verifiers.

See the [signing table](Tests/SigningCampaign.md). Seed 829 of the verification stage ran 16,384
mutations, 128 regrinds and 50 valid controls, and found no disagreements:

- 16,564 comparisons for fast Lean and for Python;
- 15,197 for leanVM;
- 12,465 through the Solidity ABI.

Every regrind passed the digit check and was rejected at the root.

`.github/workflows/formal-campaign.yml` runs both stages every night, with the date as the seed and
six keys, six messages per key, 8,192 mutations and 32 regrinds of each kind. It uploads the reports
and any mismatches. A pull request that changes the campaign scripts runs a short version.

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
