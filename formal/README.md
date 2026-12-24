# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of leanXMSS. |
| [`Model/`](Model) | The classical and quantum random permutation models, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/Core/`](Scheme/Core) | The Init-only reference for leanXMSS, Keccak-f, Keccak-256 and SHAKE256. |
| [`Scheme/Spec.lean`](Scheme/Spec.lean) | The specification's algorithms, word for word as upstream writes them, over the model's oracle hashes and the shared definitions of `Scheme/Core/`. |
| [`Audit/`](Audit) | The scheme at the audit pin `3b90ffe`, word for word, and the proof that `Scheme/` computes the same. See [AUDIT-DELTA.md](AUDIT-DELTA.md). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

[MAINTENANCE.md](MAINTENANCE.md) lists what each check guarantees, where it runs, and the rules for changing
the reference.

## Theorems

### Security and correctness

A key may be pruned to the leaf indices below `2^b`, for `b ≤ 32` (`Spec.scheme b`; `b = 32` is the whole tree): it
generates the `2^b` one-time keys of those leaf indices and the tree above them, and at each level `z` from `b` up
replaces the subtree beside them (node `1` of level `z`) by a surrogate, `SHAKE256(P ‖ A(8, 0, z, 1) ‖ S)` read to 20
bytes. Its derivation of `P` binds its last leaf index `2^b − 1`, and its signer refuses the leaf indices from `2^b` up.
The verifier is the same for every `b`.

**One key per seed.** A seed generates one key, at one pruning `b`. The application must never generate a second key
from a seed it has used, whatever the pruning: in particular it must not use a seed for `b = 20` and later the same
seed for `b = 21` to extend the key. To sign at more leaf indices, it generates a new key from a fresh, uniformly
random seed. The theorems sample an independent seed for every key and prove nothing about two keys of one seed
(see [`SECURITYMODEL.md`](SECURITYMODEL.md#one-key-per-seed)).

- `unforgeability` (`Statements/Security.lean`): for any fixed `b`, proof of strong unforgeability (SUF-CMA) in the
  random permutation model, at 159 bits, for one user with a key pruned at `b`. The adversary chooses the leaf index
  of each signing request; a forgery for a user to which it requested one leaf index twice does not win. See
  [`SECURITYMODEL.md`](SECURITYMODEL.md) for nuances on the bit-security notion.
- `unforgeabilityMultiUser` (`Statements/Security.lean`): for any fixed `b`, strong unforgeability for the multi-user
  setting, at 158 bits for up to `2^40` users, all with keys pruned at `b` (see [`SECURITYMODEL.md`](SECURITYMODEL.md)
  for more details, and for users with different prunings).
- `qrpmUnforgeability` and `multiUserQrpmUnforgeability` (`Statements/QuantumSecurity.lean`): for any fixed `b`,
  proofs of single-user and multi-user (up to `2^40` users, all pruned at `b`) strong unforgeability in the quantum
  random permutation model (QRPM) against parallel coherent `π`/`π⁻¹` adversaries, with closed-form `(P, q)` bounds and
  a `1/2` guarantee at `q ≤ 2^40`, `P * q ≤ 2^109`. See [`SECURITYMODEL.md`](SECURITYMODEL.md).
- `correctness` (`Statements/Correctness.lean`): for any fixed `b`, a seed, a leaf index below `2^b` and a message, the
  signer returns a valid signature, except with negligible probability.

### Performance

- `fixedCosts` (`Statements/Costs.lean`): worst-case costs of key generation (`266 · 2^b + 2 · (32 − b)` calls of
  `π`) and of verification (126).
- `signingCost` (`Statements/Costs.lean`): worst-case cost of signing a message at a leaf index that an adversary
  chooses, except with negligible probability, for any fixed `b`.

### Executable operations

[`Implementation.verify_eq_reviewed`](Statements/Implementation.lean) proves that the fast Lean
verifier agrees on every public key, message and signature with the oracle specification interpreted
over Keccak-f[1600]. [`Implementation.verifyBuffer_eq_reviewed`](Statements/Implementation.lean)
proves the same result for a signature supplied as a `ByteArray`. The theorems for key generation at
every pruning `b`, signing, bounded signing, the randomizer search, Keccak-256 and SHAKE256, and the
forward-only query theorems, are pinned in `StatementsCheck.lean`.

The audit pin is upstream `3b90ffe0b12ca3686240cb4024d1c30a3e7bc345`, the 160-bit scheme that
[`audit/audit-scope.md`](../audit/audit-scope.md) scopes. An earlier audit reviewed the 143-bit scheme at
`8bb05c9cf45d2e1b88e7183acb883ec7420a9425`. [AUDIT-DELTA.md](AUDIT-DELTA.md) lists what changed
relative to the pin.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Security model

The classical and quantum security games (with several users and leaf indices), the definition of bits of security, the
multi-user theorems and what the theorems do not cover are explained in [`SECURITYMODEL.md`](SECURITYMODEL.md). The
model follows leanSPHINCS, except that the signing oracle also takes a leaf index, and a forgery for a user to which the
adversary requested one leaf index twice does not win. Both the classical and quantum theorems hold for every pruning
`b`, with all users pruned at the same `b` (for users with different prunings, see *Users with different prunings*).

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
lake comparator       # sandboxed statement, axiom, and kernel check against Challenge.lean (needs bwrap)
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXMSS.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the Lean known answers in `Tests/`. The signing known answer
that rebuilds 1,024 one-time keys (upstream's `sign lowSecretKey 235` in `Tests/Spec.lean`) runs in the native
corpus replay instead ([`Tests/SigningCorpus.jsonl`](Tests/SigningCorpus.jsonl)).
`python3 scripts/check_audit_copy.py` checks that `Audit/Pin3b90ffe/` is the text at the audit pin.

`Challenge.lean` (configured by `comparator.json`) states all 9 headline theorems using only `Model/` and
`Scheme/Spec.lean`, with no `Proof/` imports. Running `lake comparator` independently verifies in a `bwrap`
sandbox that `leanXMSS` proves those exact statements using only `[propext, Quot.sound, Classical.choice]`,
closing `lake build`-only gaps such as `debug.skipKernelTC` or instance/delaborator overrides in `Proof/`.

The security proof is adapted from leanVM's `formal/lean_xmss`, the quantum random permutation model infrastructure
from `lean-sphincs`, and parts of the Keccak and permutation models from leanVM's `formal/`.

## Native runners

[Fast/README.md](Fast/README.md) lists each function the fast runner calls with its equality to
the reference and to the reviewed specification. It explains the opt-in `@[csimp]` module that
runs reference code at fast speed, and states what the compiled runners trust beyond the proofs.

```sh
lake build ref fast HashSigTools.Runner.ImportPolicy
lake env lean scripts/CheckReferenceImports.lean
lake env lean scripts/CheckFastImports.lean
python3 scripts/check_runners.py Tests/VerificationCorpus.jsonl Tests/SigningCorpus.jsonl \
  Tests/SigningSearches.jsonl Tests/RetainedLevels.jsonl
python3 scripts/check_verify_protocol.py
python3 scripts/check_signing_cache.py
```

Each executable reads one JSON request per line and writes one response. Both accept the same requests.
`keygen` takes a hex `seed` and the pruning `b` (at most 32) and returns the public key `pk` and the
decoded `key` object: `seed`, `P`, `prf`, `root`, `b` and the stored levels `upper`, from level
`min(10, b)` to the root. `sign` takes a hex `message`, an `index` and a `key`. `verify` takes hex
fields `pk`, `message` and `signature`; the signature carries its leaf index. `verifyMany` takes a
list of such objects in `requests`. `keccak` and `shake`
take hex `data`. SHAKE also takes the byte count `size`.

`signBounded` takes the same fields as `sign` plus a numeric `limit`. It returns an object
with `signature` (hex or null) and `tries`. Invalid messages and leaf indices from `2^b` up return
zero tries. `randomizerTries` takes hex `P`, `root`, `message`, and `base` (big-endian), plus
numeric `index`, `limit`, and `start`. It returns `found` (randomizer and digits, or null) and
`tries`. The [search fixtures](Tests/SigningSearches.jsonl) cover zero attempts, exhaustion just
below a match, a start on the match, the next match, starts up to eight before a match with limits
four and eight, other leaf indices and message lengths, wraparound modulo `2^160` and the carry out
of the randomizer's low 16 bits. The theorem for `signTriesWith` covers every limit.

All fixtures come from upstream's Python reference signer `evm/xmss.py` through
[`scripts/make_fixtures.py`](scripts/make_fixtures.py), which swaps in faster sponges after checking
them against xmss.py's own (`scripts/pyxmss.py`). No Lean code computes an expected value. The
verification corpus holds the vectors of `Tests/Spec.lean` with the tampered variants that file
checks, and signatures at the lowest and highest leaf indices.

By default each signing request rebuilds the `2^c`-leaf block of its leaf index, `c = min(10, b)`. Start
`.lake/build/bin/fast --cache-block` to reuse one [lower tree](Fast/SigningBlock.lean)
across `sign` and `signBounded` requests in the same process. This retains the secret
seed, public parameter and tree until a successful signature replaces the block or
the session ends. Reuse requires the same seed, public parameter, block height and aligned block
of indices. The PRF key, root and upper siblings come from the current request.
Invalid requests and exhausted searches leave the cache unchanged. The caller must
still allocate each leaf index only once. The runner does not track used indices.

The [cache proof](Proof/Fast/SigningBlock.lean) shows that the signature and attempt
count agree with stateless signing for every incoming block and attempt limit.
`Implementation.signCached_eq_reviewed`, pinned in `StatementsCheck.lean`, states the same
against the reviewed bounded signing. `Implementation.signCachedUsing_eq_reviewed`,
`Implementation.keygenUsing_eq_reviewed` and `Implementation.randomizerTriesUsing_eq_reviewed`,
also pinned, cover the `--parallel` runner.
The [session test](scripts/check_signing_cache.py) checks key changes, failed searches,
the transition from leaf 1,023 to 1,024 and a key of one 8-leaf block in all four combinations of cache and
parallel settings. It also compares key generation at `b` = 3, 9, 10 and 11, and searches whose first
two matches lie in different tasks of the second parallel window.

Both fast runners accept `--parallel` to distribute key generation, signing
block construction and randomizer search across the Lean task pool.
The default stays sequential.
For example, to use eight worker threads and retain the last block, run
`LEAN_NUM_THREADS=8 .lake/build/bin/fast-native --parallel --cache-block`.
Omit `--cache-block` to discard each block after signing. Verification is
unchanged. Full-budget signing overlaps search and tree construction when the runner needs a new block.

Key generation hashes the `2^b` one-time keys below `2^b`, the tree above them and two hashes per
level from `b` up (the surrogate and the parent), so `keygen` serves every pruning directly; the keygen
refinement covers every `b` through the same functions the runners call.

The [reference text](Scheme/Core/Reference.lean) depends only on Init. The reference executable
uses that text with readable Keccak-f. The fast executable uses a proved packed permutation,
fixed-size chains and parent hashes over 20-byte nodes, and array-backed Merkle levels. Every
tweakable hash starts with the 42-byte header `P ‖ ADRS`, so 20-byte nodes fall off the 8-byte lane
boundaries. Verification packs pairs of endpoints into this layout. Key generation and signing
generate WOTS leaves eight at a time, one per vector lane, and compress the chain ends without
serializing them ([LeafBatch.lean](Fast/LeafBatch.lean)).
[Randomizer search](Fast/Search.lean) packs the 124-byte digest input once per run of low 16-bit
counters. Each trial replaces two bytes in lane 2 and sums the weights of the 20 digest bytes.
Only a match needs the full digit list. The [proof](Proof/Fast/Search.lean) covers arbitrary
starting counters, budgets, carries and wraparound modulo `2^160`, including the general
sponge fallback for longer inputs. The import checks walk both
transitive closures and reject project-level compiler overrides, with a narrow exception
for Lean's generated constructor index in the reference core.

[The implementation theorems](Statements/Implementation.lean) connect the fast runner operations
to the oracle spec specialized to Keccak-f. The forward handler returns an error on an inverse or
coin query. The theorems show that the scheme operations always return the corresponding successful
result, for arbitrary byte inputs, prunings and leaf indices. Three structural theorems classify all
queries of keygen, sign, and verify as forward queries, for every possible oracle answer.

### Verifying a 160-bit signature

Call `Fast.verify pk message signature` for a byte list or `Fast.verifyBuffer pk message signature`
for a `ByteArray`. Both check the input lengths and the digit sum before decoding the WOTS values
and path. The first four signature bytes encode the index and the next 20 hold the randomizer.
Only these 24 bytes become lists in the buffer verifier.

For each JSON `verify` request, `fast` and `fast-native` [decode the signature](Runner/Fast/Hex.lean)
directly into a `ByteArray` and call `Fast.verifyBuffer`. The public key and message still use
the shared list decoder. Malformed signature hex goes through the shared decoder to preserve
the first error. The reference runner and its `verifyTrace` operation use lists throughout.
[The proof](Tests/Hex.lean) covers every parsed request, including missing fields, wrong types
and invalid hex. [The protocol test](scripts/check_verify_protocol.py) compares compiled
replies in a session that mixes valid and malformed requests.

The [list reader](Fast/Signature.lean) consumes each 20-byte node in one pattern match and
returns the suffix for the next field. The buffer reader checks the bounds once per node.
[Both readers](Proof/Fast/Signature.lean) agree with the reference layout, including on short
inputs. The [tree walk](Fast/VerifyPath.lean) uses the current index's low bit to order each
pair and divides the index by two to advance to the parent. Its [proof](Proof/Fast/VerifyPath.lean)
relates that index to the original leaf index at every level.

[Verification compression](Fast/VerifyCompression.lean) feeds the 42-byte header and 80 WOTS
endpoints into Keccak as twelve full blocks and a ten-byte tail. It carries two bytes across
each pair of endpoints and uses the shared final padding code. For other header lengths or
node counts it calls the general compressor. [The proof](Proof/Fast/VerifyCompression.lean)
checks the complete layout against that compressor for arbitrary inputs.

For a list of `Fast.Verification` records (public key, message, signature buffer), use
[`Fast.verifyMany`](Fast/BatchVerify.lean). It returns one Boolean per request in input order.
On an eight-lane build, groups of eight prepare their leaves independently and climb the 32
levels together. Requests can have unrelated keys and indices. A length or weight rejection
leaves the other paths in that group to finish individually without repeating WOTS recovery.
Short tails and four-lane builds use individual verification. [The batch proof](Proof/Fast/BatchVerify.lean)
covers every list, including mixed results. The JSON operation `verifyMany` takes a list `requests` of objects
with the `verify` fields and returns the list of verdicts. A malformed row fails the whole request with
the first row's error.

Run `.lake/build/bin/benchVerify Tests/VerificationCorpus.jsonl` after `lake build benchVerify`.
It times both input representations on valid signatures and checks that the buffer verifier
rejects the invalid fixtures. The buffered timing excludes conversion to a `ByteArray`.
The last line compares individual calls with `verifyMany` over 16 valid requests, cycling
through the valid fixtures as needed. It reports time per signature, excluding queueing.
Append `--check` to enforce the individual list and buffer time budgets on a pinned core.

### Shared tooling

The shared kernels work on 20-byte nodes (`Node20`). The [packed permutation](vendor/hashsig-tools/HashSigTools/Fast/Keccak.lean) groups the
24 rounds into six calls of four rounds each. Keccak and SHAKE consume full 136-byte
blocks directly from the input list. The [SHAKE256 implementation](vendor/hashsig-tools/HashSigTools/Fast/Shake.lean)
writes output bytes directly from packed lanes. Its [proof](vendor/hashsig-tools/HashSigTools/Proof/Shake.lean) covers
all input and output lengths. The readable and packed Keccak code, refinement proofs, line protocol, import
policy, and the Python campaign infrastructure live in
[`lean-hashsig-tools`](https://github.com/alexanderlhicks/lean-hashsig-tools).
[`UPSTREAM_REVISION`](vendor/hashsig-tools/UPSTREAM_REVISION) records the source commit for
this checkout's Lake path dependency. Update both consumers from that repository. The
vendored package lets CI build from its own checkout credentials. The import guard also
checks the shared modules and keeps the packed modules out of the reference executable.

### Differential campaign

The campaign has two stages. `scripts/fuzz_sign.py` compares key generation and signing:

- **Keys.** The specification's `keygen S b` prunes the key to the leaf indices below `2^b`, as
  `evm/xmss.py`'s `keygen_range(S, 0, 2^b − 1)` and leanVM's `lpq_xmss_secret_key_from_seed_pruned`
  do. Python, leanVM, fast Lean and (up to `b = 7`) the reference runner must return the same public
  key, and the runners the same secret key as Python's levels give.
- **Signatures.** Python, leanVM and fast Lean must return the same signatures and refusals. The
  runners sign with the key their own key generation returned. The reference runner repeats the first
  message of each key.
- **The top of the index space.** One more key covers the top 1,024 leaf indices. The specification's
  key generation starts at 0, so only Python and leanVM sign with it, and every verifier checks the
  signatures.

The first keys are at `b` = 0, 3, 7 and 10, with all-zero and all-`ff` seeds for the first two. The
first key also signs wrong-length messages and leaf indices `2^b` and `2^32`. Every fresh signature
must then pass all four verifiers.

`scripts/fuzz_verify.py` checks fast Lean one signature at a time and through `verifyMany`, once on
each mixed batch and once on just the requests that reach the root, so that full groups climb their
paths together. It mutates valid signatures, keys and messages. It cycles through the key and
message fields and lengths, the leaf index, the randomizer, the WOTS chains and both parts of the
authentication path. `--extra-corpus` adds the fresh signatures from the first stage as fixtures.

For each valid fixture, the campaign searches deterministically for three regrinds: the nearest
randomizer (`randomizerRegrind`), message (`messageRegrind`) and leaf index (`leafIndexRegrind`) whose
digest digits also sum to T but differ from the signed ones. The digit check passes, the chains then run from the wrong
positions, and the campaign requires the reference to reject at the final root comparison. The reference
runner's `verifyTrace` operation classifies the exit from the input checks and the observed hash calls.
The campaign checks all six exits and writes a [region-by-exit table](Tests/VerificationCoverage.md).

The commands below need:

- PyCryptodome, for the Python implementation's Keccak-256;
- Foundry with solc 0.8.39, for the comparison with the assembled EVM verifier (`evm/bytecode`);
- the x86-64 Linux archive of
  [leanVM bindings v0.25.0](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.25.0).

leanVM's signatures are the specification's, leaf index included. The EVM verifier reverts on
arguments of the wrong length; the harness counts a revert as a rejection.

```sh
lake build ref fast
gh release download bindings-v0.25.0 --repo leanEthereum/leanVM \
  --pattern lean-pq-zig-0.25.0.tar.gz --dir .lake
(cd .lake && echo '24ebc6a3842b9557d8ed9894a236922661c7df11bcd11e56f6fd6a54cc1f0cf4  lean-pq-zig-0.25.0.tar.gz' | sha256sum -c -)
tar -xzf .lake/lean-pq-zig-0.25.0.tar.gz -C .lake
cc -shared -Wl,--whole-archive .lake/lean-pq-zig-0.25.0/native/x86_64-linux-gnu/liblean_pq_native.a \
  -Wl,--no-whole-archive -ldl -lpthread -lm -o .lake/libleanvm.so
python3 scripts/fuzz_sign.py --seed 20261215 --keys 8 --messages 6 --heights 0 3 7 10 \
  --reference-messages 1 --workers 4 --leanvm .lake/libleanvm.so \
  --emit-valid .lake/campaign/fresh-valid.jsonl --report Tests/SigningCampaign.md
python3 scripts/fuzz_verify.py --seed 829 --mutations 16384 --workers 4 \
  --extra-corpus .lake/campaign/fresh-valid.jsonl --leanvm .lake/libleanvm.so --solidity \
  --coverage-table Tests/VerificationCoverage.md
```

Each stage appends disagreements to a mismatch file under `.lake`. Pass the verification stage's
file to `fuzz_verify.py --replay`, with a separate `--mismatches` output, to reproduce them. A signing
mismatch row records the key seed and message rather than a request: rerun `fuzz_sign.py` with the
same `--seed` and size options to reproduce it.

Seed 20261215 of the signing stage found no disagreements:

- nine keys: eight at b = 0, 3, 7, 10, 1, 1, 2 and 4 from Python, leanVM and fast Lean (all but the
  one at b = 10 also from the reference runner), and the top-of-range key from Python and leanVM;
- 59 signing requests, compared across 59 Python, 58 leanVM, 53 fast-Lean and 8 reference-runner
  outputs, with 5 refusals;
- 54 fresh signatures, accepted by all four verifiers.

See the [signing table](Tests/SigningCampaign.md). Seed 829 of the verification stage ran 16,384
mutations, 183 regrinds and 61 valid controls, and found no disagreements: 16,628 comparisons each for
fast Lean, `verifyMany` on mixed batches, Python, leanVM and the Solidity ABI, and 4,711 for `verifyMany` on
the requests that reach the root. Every regrind passed the digit check and was rejected at
the root. The same seeds with the native runner (`--fast-runner fast-native`, with
`--parallel` for signing) also found no disagreements.

`.github/workflows/formal-campaign.yml` runs both stages every night, with the date as the seed and
six keys, six messages per key and 8,192 mutations. It uploads the reports
and any mismatches. A pull request that changes the campaign scripts runs a short version.

### 160-bit verification inputs

For a 20-byte public seed, the [header reader](Fast/VerifyHeader.lean)
constructs the first five lanes directly for the WOTS chains and
authentication path. The layer and tree fields are zero. Bytes 29–33
hold the kind and key-pair index. The [proof](Proof/Fast/VerifyHeader.lean)
equates the result to `singleInit` for arbitrary addresses and seed lengths.
Unusual seed lengths still use the general initializer.

The [digest reader](Fast/Message.lean) consumes three groups of 40 bytes.
The first contains the randomizer and public seed, the second the root
and frame, and the third the message. The next word holds the four-byte
index followed by the first padding byte. The [proof](Proof/Fast/Message.lean)
compares the entire padded state with the general one-block initializer
and covers the fallback for other field lengths. The reference stays unchanged.

To exercise both layouts, run the commands below from `formal/`. The leaf
check also compares the compiled headers and digests against the general
paths for boundary lengths, oversized indices and all digest words.

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
.lake/build/bin/benchVerify-native --leaves
taskset -c 4 .lake/build/bin/benchVerify-native Tests/VerificationCorpus.jsonl --check
```

On a shared AVX-512 VM, we alternated the native build at `d7df59e` with
the two input changes on CPUs 4, 16, 22 and 25. Each CPU ran six rounds
with seven valid signatures, giving 168 pairs. Times are medians of
the per-signature medians over 200 timed calls. The last column takes
the median percentage reduction paired by CPU, round and signature.
JSON and process startup are outside the timed region.

| Input | Baseline (µs) | Updated (µs) | Paired reduction |
| --- | ---: | ---: | ---: |
| Byte list | 209.0 | 194.3 | 4.3% |
| Byte array | 253.4 | 241.9 | 5.9% |

These numbers include the conversion of the byte array to a list in the
baseline verifier. The byte-array reduction ranged from 2.6% to 8.6%
across CPUs. Host load varied throughout.

### CPU-specific build

`lake build fast` builds the portable executable. To let LLVM use the local CPU's
vector instructions, run the following from `formal/` with the pinned Lean toolchain.

```sh
export PYTHONPATH=vendor/hashsig-tools/python
python3 -m hashsig_tools.native
python3 scripts/check_runners.py --runner fast-native Tests/VerificationCorpus.jsonl Tests/SigningCorpus.jsonl Tests/SigningSearches.jsonl
```

The helper links `.lake/build/bin/fast-native` separately. Add `--bench` to build
`benchVerify-native` as well. [Fast/README.md](Fast/README.md#the-cpu-specific-build) explains which
modules it recompiles, with which flags, and what that adds to the trusted code. The build
is specific to the machine: rebuild on each target and after source changes.

### Parallel mode

With `--parallel`, [`BlockTree.parallel`](Fast/BlockTree.lean) builds complete trees of height 10
or more as 32 contiguous subtrees, one task each, and hashes their roots into the top five levels.
The [randomizer search](Fast/Search.lean) stays sequential up to 2,048 attempts. Beyond that, each window
covers up to 65,536 attempts in up to 32 tasks. The caller waits for the whole window and takes the
hit with the smallest offset, so a later task finishing first cannot change the result. When a full-budget
signing request needs a new block, the search runs on the calling thread while the subtrees build. If the
search is exhausted, the new block is dropped and the previous cache kept.

The proofs ([tree](Proof/Fast/BlockTree.lean), [search](Proof/Fast/Search.lean),
[signing](Proof/Fast/SigningBlock.lean)) use the logical meaning of `Task.spawn` and `Task.get`.
The compiled tests and the campaign's native signing stage exercise the scheduler.

```sh
python3 scripts/bench_parallel.py --runs 48
```

The [benchmark](scripts/bench_parallel.py) pins the serial runner to one CPU and gives the parallel
runner the listed CPU counts with matching `LEAN_NUM_THREADS`. Tasks cost more than they save on one or two
CPUs, so the default stays sequential.

### Benchmarks

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 11 .lake/build/bin/benchVerify-native Tests/VerificationCorpus.jsonl --check
PYTHONPATH=vendor/hashsig-tools/python taskset -c 11 python3 -m hashsig_tools.benchmark xmss \
  --runner .lake/build/bin/fast-native --runs 12 --keygens 9 --leanvm .lake/libleanvm.so
```

The first command times verification in process, without JSON. The second times key generation at
`b = 10`, signing and verification through a warmed runner, including the JSON round trip, and calls leanVM
0.25.0 through its C ABI on the same inputs. It checks that public keys and signatures match. Use an idle
core. `python3 scripts/verification_inputs.py --count 120` writes more signatures for the first command, and
`--mutations` adds rejected ones.

`fast-native` on one pinned core of a shared AVX-512 VM at about 2.1 GHz, December 2026:

| Operation | Lean | leanVM 0.25.0 |
| --- | ---: | ---: |
| Key generation, `b = 10` | 24.6 ms | 40.1 ms |
| Signing, block rebuilt | 28.7 ms | 42.5 ms |
| `verifyBuffer` | 80–94 µs, typically 81 | 81.6–82.0 µs |
| `verifyMany`, groups of eight, per signature | 66–72 µs | — |

The verification rows predate the direct header and digest packing described above.

### Earlier measurements

The measurements for the 143-bit parameters (18-byte nodes, leanVM 0.23.0), with the experiments
behind each optimization and the layouts that the 160-bit port removed, are in
[this file at `207dd39`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/207dd39221cec44fd2b875425e566d4b6cb82cfe/formal/README.md#earlier-measurements).
They do not describe the current code.

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
