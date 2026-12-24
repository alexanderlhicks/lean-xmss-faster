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
fields `pk`, `message` and `signature`; the signature carries its leaf index. `keccak` and `shake`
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
covers every list, including mixed results. The JSON runner continues to process one line at a time.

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

`scripts/fuzz_verify.py` mutates valid signatures, keys and messages. It cycles through the key and
message fields and lengths, the leaf index, the randomizer, the WOTS chains and both parts of the
authentication path. `--extra-corpus` adds the fresh signatures from the first stage as fixtures.

For each valid fixture, the campaign searches deterministically for two regrinds: the nearest
randomizer (`randomizerRegrind`) and the nearest message (`messageRegrind`) whose digest digits also
sum to T but differ from the signed ones. The digit check passes, the chains then run from the wrong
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
mutations, 122 regrinds and 61 valid controls, and found no disagreements: 16,567 comparisons each for
fast Lean, Python, leanVM and the Solidity ABI. Every regrind passed the digit check and was rejected at
the root. The same seeds with the native runner (`--fast-runner fast-native`) also found no
disagreements.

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

### Earlier measurements

The measurements and experiments in the following sections were taken on the 143-bit parameters
(18-byte nodes after a 32-byte header, 36-byte messages, the leaf index outside the signature). Several
of the layouts they describe were removed in the port to the 160-bit parameters, with their proofs:
the 18-byte eight-leaf SHAKE and compression batches (replaced by the 20-byte `LeafBatch.run8With`), the three-step chain kernel (`Chains3`), mixed-length WOTS
recovery (`MixedRecover`), packed WOTS compression (`VerifyCompression`) and the verification path
cache (`CachedVerify`). They are kept as a record for re-optimizing the 20-byte layouts. The benchmark
modes that remain in `benchVerify` are the corpus timing and `--leaves`, `--parents` and `--block`.

### Four-way and eight-way Keccak

The [four-way](vendor/hashsig-tools/HashSigTools/Fast/Four.lean) and
[eight-way](vendor/hashsig-tools/HashSigTools/Fast/Eight.lean) kernels
interleave corresponding 64-bit words and apply the same Lean round to
each state. The [four-way proof](vendor/hashsig-tools/HashSigTools/Proof/Four.lean)
and [eight-way proof](vendor/hashsig-tools/HashSigTools/Proof/Eight.lean)
equate each permutation to independent scalar calls in input order.

The [eight-chain loop](vendor/hashsig-tools/HashSigTools/Fast/Chain8.lean)
interleaves the templates once and feeds each digest into the next step.
It takes two groups of nine SHAKE lanes at a time and uses the four-chain
loop for a final unpaired group. The [chain proof](vendor/hashsig-tools/HashSigTools/Proof/Chain8.lean)
shows that one batch of eight gives the same results as two batches of four
for every step count. It covers both settings of the build option, preserves
input order and handles incomplete groups.

The [four-chain loop](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/vendor/hashsig-tools/HashSigTools/Fast/Chain18.lean) takes
a starting step and a count. It keeps the Keccak states interleaved between
steps and feeds the first 18 bytes of each digest directly into the next input.
The generated C can reuse the 800-byte state when it has a single owner.
The [loop proof](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/vendor/hashsig-tools/HashSigTools/Proof/Chain18.lean) equates
the result to four scalar chains for arbitrary templates, inputs, starting steps
and counts, including zero.
The proof covers the Lean definitions. Lean's compiler and LLVM generate the
machine instructions and remain part of the trusted toolchain.

[Fast.verify](Fast/Driver.lean) checks list lengths in groups of eight
bytes. It stops early on oversized inputs. The [node reader](Fast/VerifyPath.lean)
borrows the signature list while decoding an 18-byte node, avoiding reference
count updates on each byte. It returns the unread suffix so that verification
can continue directly from the last WOTS value into the authentication path.

For an existing `ByteArray`, call `Fast.verifyBuffer pk index message signature`.
As with the list API, pass the leaf index separately. The verifier checks the
array size and reads the 18-byte randomizer, 72 WOTS values and 32 siblings
directly by offset. The [reader proof](Proof/Fast/VerifyPath.lean)
shows that machine-word offsets cannot wrap on the fast path and that the
decoded nodes agree with the list reader. Both entry points use the same
verification logic. [`Implementation.verifyBuffer_eq_reviewed`](Statements/Implementation.lean)
relates the array API to the reviewed specification on arbitrary inputs.

[Fast.climbBuffer](Fast/VerifyPath.lean) checks the range of all siblings
once before a scalar climb. If the range fits in the buffer and the
machine address space, Lean can inline each read into the next parent
block. Otherwise it falls back to the per-node reader, which zero-pads
short reads. [`climbBuffer_eq`](Proof/Fast/VerifyPath.lean) proves agreement
with `climbPath` for every buffer, offset and path length.

Both loops keep the Keccak state between
successive parent hashes. Only the first 18 output bytes feed the next
parent. Rebuilding the entire padded input from the header, address and
children lets the compiler reuse the 200-byte buffer when it has a single
owner. The [path proof](Proof/Fast/VerifyPath.lean) equates this loop to
the node-by-node implementation for every starting height, index, state
and sibling reader. The ordinary and batch verifiers compare the final
node directly with the decoded public root. The [root comparison proof](Proof/Fast/Driver.lean)
also covers wrong lengths, including short roots that would otherwise
match after zero padding.

After checking the public key length, [`verifyHeaders`](Fast/Driver.lean)
uses `popNode` to decode the first 18 bytes once. The unread suffix is
the public seed. Buffered, cached and batch verification reuse the packed
root for the message digest and final comparison, avoiding a copy of the
root list. The cache format is unchanged. Code constructing a
[`BatchVerify.Path`](Fast/BatchVerify.lean) directly now supplies
`expectedRoot : Node`. Reading `path.expected` still returns the bytes.

The root starts at byte offset 36 in the digest input, halfway through
lane 4. [`finishRootBlock_eq`](Proof/Fast/Driver.lean) proves that the
shifts across lanes 4–6 give the same block as the byte reader.
`messageDigestRoot_eq` covers the digest including the length fallback,
and `verifyBuffer_split_eq` proves agreement with splitting the key by
`take` and `drop` for every input.

[`readPackedSeed`](Fast/VerifyPath.lean) decodes the remaining 18 bytes
using the same prefix reader as the root. The seed starts at byte 18 of
the digest input. Its first six bytes follow the randomizer in lane 2,
the next eight fill lane 3 and the last four share lane 4 with the root.
[`messageBlockSeed_eq`](Proof/Fast/Driver.lean) proves that shifting the
packed words gives exactly the block assembled from the seed bytes.
`messageDigestSeed_eq` proves digest equality for the lengths checked by
the verifier. The standalone byte readers retain their length fallbacks.

Only after the digest passes the weight check does the verifier build
the WOTS recovery, WOTS compression and Merkle path headers.
[`VerifySeed.header`](Fast/VerifyHeader.lean) puts the same packed seed
in the first three lanes and the domain and key-pair index in the fourth.

[`verifyHeaders_eq`](Proof/Fast/Driver.lean) proves agreement with
constructing the three headers separately for every request. On a
cache miss the upper and lower paths use the same tree header.

[Fast.messageDigest](Fast/Driver.lean) packs the 122-byte message hash
input directly into Keccak lanes. Five lanes cross field boundaries.
The packer combines the two, four or six remaining bytes with the start
of the next field, avoiding a concatenated list and array. Nonstandard
lengths use the general hash. The [packing proof](Proof/Fast/Driver.lean)
covers the four-byte big-endian index, padding and both length branches.

[`messageDigestBuffer`](Fast/Driver.lean) reads the first 16 signature
bytes into two Keccak lanes. The last two randomizer bytes share the next
lane with six public seed bytes. The buffer and list readers use the same
code for the remaining lanes. [`messageBlockBuffer_eq`](Proof/Fast/Driver.lean)
proves that the padded blocks agree. [`messageDigestBuffer_eq`](Proof/Fast/Driver.lean)
proves that the digest agrees for every buffer, including the fallback
for short buffers and nonstandard field lengths.

Every verification path checks the digest weight before WOTS recovery.
Buffered, cached and batch verification keep the digest packed. They
read each two-bit digit by index, first to group chains and again to
restore the recovered endpoints to signature order. The list API still
uses the original digit list.

[`digestDigit_eq`](Proof/Fast/Driver.lean) proves that all 72 indexed
reads reproduce that list in order. The [grouping proof](Proof/Fast/VerifyPath.lean)
and [endpoint proof](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/VerifyCompression.lean) cover both passes.
[`recoveredDigest_eq`](Proof/Fast/Driver.lean) equates the resulting
compression input and path offset, including the fallback for short
buffers and nonstandard seed lengths.

The single-signature path cache (`Fast.verifyCached`, `Fast.PathCache`) was removed with its
proofs in the port to the 160-bit parameters, as listed under [Earlier measurements](#earlier-measurements).

For multiple checks, import `Fast.BatchVerify` and pass a list of
`Fast.Verification` records to [`Fast.verifyMany`](Fast/BatchVerify.lean).
Each record carries its own `pk`, `index`, `message` and `signature` buffer.
The returned list contains one Boolean per input, in the same order.
[`Implementation.verifyMany_eq_reviewed`](Statements/Implementation.lean)
proves agreement with separate calls to the reviewed verifier for every
list, including malformed inputs.

Single, cached and batch verification pack 72 WOTS endpoints into nine
groups of eight. They reuse the key generator's layout for ten
[compression blocks](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Fast/VerifyCompression.lean). The
[compression proof](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/VerifyCompression.lean) shows that the
fused reader produces the same blocks and path cursor as the list reader
(`recovered_eq`), and that the blocks give the general compressor's digest
(`digest_prepare`).

For each group of eight signatures, the [batch loop](Fast/BatchVerify.lean)
runs the ten compression permutations and the 32 path levels across
independent signatures. Each lane uses its own seed, address, child order
and expected root. If any input fails the initial length, index or digit
checks, the other lanes finish individually using the work already done.
The final one to seven inputs also use individual verification.
The [loop proof](Proof/Fast/BatchVerify.lean) tracks the sibling offset
and remaining index bits for each lane at every level.

At each level the low bit of the current index selects the left or right
child. Dividing by two gives the parent address and the index for the next
iteration. The [path proof](Proof/Fast/VerifyPath.lean) relates the loop
to the indexed fold for every starting level, path length and index.

[WOTS recovery](Fast/Recover.lean) reads each signature value once and
places it directly into the group for its starting digit. Each unfinished
chain keeps its original index. The reader also returns the exact cursor
where the authentication path begins. This removes the intermediate
72-node list and the separate walk to classify its values.

For buffered verification, [`Signature.readWots`](Fast/VerifyPath.lean)
checks the entire 1,296-byte range once and reads two nodes per step.
It prepends the second node first so even two chains with the same digit
stay in order. A short or unaddressable range uses the per-node reader.
[`readWots_eq`](Proof/Fast/VerifyPath.lean) proves equality of all four
groups and the path offset for arbitrary buffers, offsets and digit lists.
[`recoveredBuffer_eq`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/VerifyCompression.lean) carries that
equality through to the prepared compression input.

Digit 3 already supplies the endpoint. The AVX-512 build uses batches of
eight for groups of five or more. Other builds use batches of four. For
two to four remaining chains both builds use four lanes. An incomplete
batch repeats its last input to fill unused lanes and discards the extra
outputs. A lone chain runs on the scalar path.

For the eight-way batches, [`Chains3.runEight`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Fast/Chains3.lean)
packs each chain index into its address word once. It keeps those
eight words across the remaining steps. Digit 0 crosses two step
boundaries, digit 1 crosses one, and digit 2 needs a single permutation.
At each boundary `recoverTransition` finishes the last eight rounds,
uses the first 18 bytes of each digest to rebuild a padded block with
the next counter, and runs its first eight rounds. Key generation and
recovery share `runPacked`. Key generation starts at digit 0 and
supplies precomputed address words for consecutive indices.

[`runEight_eq`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/Chains3.lean) proves equality to `Chain8.run`
for all eight indices, all input nodes and every starting digit. For
digits at least 3 it returns the input unchanged. The proof covers
the Lean definitions. The compiled checks compare all eight outputs
against the general loop, including repeated and out-of-order indices.

A second pass through the digits restores signature order by taking
one result at a time from the four lists. The loop borrows the lists and
keeps the previous seven nodes. At every eighth node it packs the group
directly, skipping the ordered endpoint list and its length check.
If the digits run out, the remaining inputs all belong to group zero. The [reader proof](Proof/Fast/VerifyPath.lean)
shows that this produces both the same endpoints and the same cursor as
reading the nodes separately, for arbitrary inputs and digit lists.
It uses the [chain proof](Proof/Fast/Recover.lean) for the four- and
eight-lane batches, including incomplete batches. The
[driver proof](Proof/Fast/Driver.lean) connects both entry points to the
reference verifier. Key generation starts all chains at zero and skips grouping.

The single-leaf function `wotsPkNode` uses a
[packed SHAKE256 reader](vendor/hashsig-tools/HashSigTools/Fast/ShakeChains.lean).
It collects the 17 output lanes of each block and unpacks nine lanes at a time
into four 18-byte starting values. Each group goes straight into the chain loop.
This produces 72 starts from ten blocks without building a 1,296-byte list or
a list of starting nodes. The [proof](vendor/hashsig-tools/HashSigTools/Proof/ShakeChains.lean)
covers groups spanning blocks and preserves the byte order and chain indices.
Public seeds of lengths other than 18 bytes use the general byte path.

[WOTS compression](Fast/Compression.lean) packs four 18-byte endpoints into nine
little-endian lanes at a time. The five header lanes and 162 endpoint lanes fill
nine Keccak rate blocks and 14 lanes of a tenth. The
[shared proof](vendor/hashsig-tools/HashSigTools/Proof/Compression.lean) covers
the lane boundaries, absorption and final padding. The [scheme proof](Proof/Fast/Compression.lean)
relates the result to the addressed hash. Both verification and key generation
avoid building an intermediate 1,296-byte list.

[Leaf generation](Fast/LeafBatch.lean) processes eight independent leaves
when generating keys or rebuilding a signing block. Each leaf has its own
address and SHAKE256 state. Both portable and native builds run the ten
SHAKE permutations and ten compression permutations across eight leaves.
Within a leaf the AVX-512 build runs nine batches of eight WOTS chains.
Other builds run 18 batches of four.

XMSS and SPHINCS share the [eight-way SHAKE and compression code](vendor/hashsig-tools/HashSigTools/Fast/Leaf8.lean)
and its [proof](vendor/hashsig-tools/HashSigTools/Proof/Leaf8.lean).
The shared code also unpacks the first 32 chain starts and packs the
first four compression blocks. Each scheme supplies the remaining blocks.

The prepared XMSS leaf generator uses a [fixed three-step loop](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Fast/Chains3.lean)
for all 72 chains. It constructs the eight chain addresses from a common
header, runs steps 0, 1 and 2, and packs the results inside each branch.
The four-way loop passes digest words directly to the next step.
On AVX-512, the eight-way loop fuses the last eight Keccak rounds of
one step with the first eight of the next. Between those groups it
extracts 18 bytes per chain and rebuilds the padded blocks with the
new counter. Each step still runs all 24 rounds. The two transitions
share a single function, and the round constants come from the
[ordinary permutation](vendor/hashsig-tools/HashSigTools/Fast/Eight.lean).

The [proof](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/Chains3.lean) equates the packed result to the
general loop for arbitrary headers, starting chain indices and inputs,
for both settings of `eightChains`. It covers the Lean definitions.
The runner and benchmark checks exercise the compiled instructions.
Verification and signing an individual WOTS message still use variable
chain lengths.

The type `Blocks 9` holds the first block and nine more. The 72 chain
starts occupy 162 of the 170 rate lanes in ten SHAKE states. Group
`i` of eight starts reads 18 lanes beginning at lane `i` of state `i`,
crossing into the next state. The endpoints go straight into the ten
compression blocks, including the header and padding. This avoids
constructing lists of individual 64-bit words at both boundaries.

The [batch proof](Proof/Fast/LeafBatch.lean) checks the lane selections,
chain addresses and padding against the list implementation. It shows
that the result equals `wotsPkNode` at each index in order for arbitrary
starting indices, counts and seeds. A tail uses a four-leaf batch when
possible and individual leaves for the last one to three. SHAKE inputs
of 136 bytes or more use the general sponge. The
[driver proof](Proof/Fast/Driver.lean) applies this equality to tree construction.

The [leaf source](Fast/LeafSource.lean) prepares three templates per
signing block or key-generation range. They hold the padded SHAKE input,
the chain header and the compression header. Each template has its own
address type. Inserting the global index at bytes 28–31 selects a leaf.
The [input proof](Proof/Fast/LeafSource.lean) checks that the result
matches constructing each address individually, including the last
block of the height-32 tree. Short tails retain the general leaf code.

The [shared tree builder](vendor/hashsig-tools/HashSigTools/Fast/Tree8.lean)
consumes two batches of eight leaves immediately to produce eight parents.
It repeats this reduction through seven levels. At height `z`, the parent
addresses start at `first / 2^z`. The [block builder](Fast/BlockTree.lean)
handles the remaining eight nodes with four-way and scalar hashes.
Other tree sizes use the [general builder](Fast/Tree.lean).

A single-use signature saves one sibling per row and skips computing
the block root. The optional signing cache keeps all 2,047 packed nodes
for subsequent signatures. Height-10 key generation also uses this
retained tree and serializes only the upper levels needed by the key.
The [shared proof](vendor/hashsig-tools/HashSigTools/Proof/Tree8.lean)
checks both schedules against scalar hashes. The [block proof](Proof/Fast/BlockTree.lean)
checks every retained level and the single-use path against the general
builder for arbitrary block offsets. The [driver proof](Proof/Fast/Driver.lean)
connects the selected siblings to the reference signature. The height-11
[fixture](Tests/RetainedLevels.jsonl) checks both retained levels against
`evm/xmss.py` using the full-range key derivation and the first 2,048 leaves.

The [verifier](Fast/Driver.lean) extracts the 72 base-four digits directly from
the first three digest lanes. It reads chain inputs and authentication nodes from
the signature after checking its length. The [refinement proof](Proof/Fast/Driver.lean)
covers all verifier inputs, including malformed signatures.

The [randomizer search](Fast/Search.lean) uses batches of eight on both
builds, independently of the WOTS setting. It only batches when all eight trials
and the following counter use the same high bytes. It handles carries and the last
one to seven trials with scalar code. The sum of the 72 base-four digits fits in
a `UInt16` because its maximum is 216. The [proof](Proof/Fast/Search.lean) preserves
the first successful randomizer, digits and logical attempt count, including wraparound.

When the search changed from four to eight trials per batch, a separate
native test of 100,000 unsuccessful candidates fell from 22.1 ms to
11.8 ms on CPU 15. These are medians of 12 requests per runner, alternating
order after one warm-up. The public parameter, root, starting randomizer
and index were zero. The message contained the 36 bytes 0 through 35.

`lake build fast` builds the portable executable. To let LLVM use the local CPU's
vector instructions, run the following from `formal/` with the pinned Lean toolchain.

```sh
export PYTHONPATH=vendor/hashsig-tools/python
python3 -m hashsig_tools.native
python3 scripts/check_runners.py --runner fast-native Tests/VerificationCorpus.jsonl Tests/SigningCorpus.jsonl Tests/SigningSearches.jsonl
```

The helper builds `fast`, targets the scalar, four-way and eight-way Keccak
kernels to the host CPU and links `.lake/build/bin/fast-native` separately.
Only the parallel kernels receive aggressive lane vectorization flags.
On AVX-512 hosts the scalar Keccak module requests a 256-bit vector width
to avoid 512-bit stores when clearing unused output lanes.
On x86-64 with AVX-512F the helper
enables `hashsig.eightChains` and raises the inlining threshold for the
eight-way permutation and the three-step WOTS module. This lets LLVM
vectorize across the step boundaries in `Chains3.recoverTransition`. Other
native targets and the portable build use four-chain batches and keep
pairs of rounds separate. The choice is fixed at build time. The native
binaries on the test host used 256-bit and 512-bit vector rotates and
ternary logic. Rebuild on each target machine and after source changes.

### AVX-512 register use in eight-way Keccak

The [native builder](vendor/hashsig-tools/python/hashsig_tools/native.py)
uses an LLVM SLP recursion limit of 20 and
`-greedy-reverse-local-assignment` only for the fused AVX-512
[`Eight` module](vendor/hashsig-tools/HashSigTools/Fast/Eight.lean).
SLP groups scalar operations into vector instructions. With Lean 4.36.0
on the test host, depth 20 kept all 232 fixed rotations in
`Eight.eightRounds` at 512 bits. Giving shorter live ranges priority
during register allocation then reduced spills. The allocator change
alone gave no clear speedup.

GNU `objdump -d -Mintel` showed 239 instructions referencing
`ZMMWORD PTR [rsp` in the previous function and 141 in the new one.
These are static counts across all branches, including allocation paths.
The Lean definitions and proofs are unchanged. The proofs cover the
permutation, while the tests check the compiled code.

The following measurements compare HashSigTools `15b873a` with
`64dd4af` on a shared AVX-512 VM. Times are medians across runs.
Savings are the median percentage reduction within matched pairs, so
they can differ from the ratio of the two medians.

| Operation | Previous | Current | Paired savings | Current faster |
| --- | ---: | ---: | ---: | ---: |
| Eight-way Keccak per permutation | 84.94 ns | 79.82 ns | 5.77% | 29/32 |
| Reduced key generation, height 10 | 23.57 ms | 22.34 ms | 5.67% | 42/48 |
| Stateless signing | 43.15 ms | 42.62 ms | 4.56% | 40/48 |
| Buffered verification | 46.02 µs | 46.43 µs | −0.71% | 11/32 |
| Batch verification per signature | 25.53 µs | 25.35 µs | 1.13% | 21/32 |

We alternated the stock native benchmark binaries on CPUs 4, 16, 22
and 25 with `--alignment` and 24 valid signatures. In a separate
experiment we fixed the round function's offset at 0, 16, 32 or 48
bytes modulo 64, reserving space for the code size difference. The
new permutation won 46 of 48 pairs across these offsets with a median
6.80% saving. The single-signature result was sensitive to placement.

Key generation and signing used warmed JSON runners on the same cores,
alternating order for 12 pairs per core after warm-up. Both used the
zero seed. Signing used the pruned 1,024-leaf fixture at indices 0–47
with message bytes 0–35 and rebuilt the block on every request.
All paired outputs matched.

### Scalar Keccak and address packing

The portable and native builds share the same four-round scalar function.
The native build lets LLVM use the host's rotate and AND-NOT instructions.
Both builds [pack address words](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/vendor/hashsig-tools/HashSigTools/Fast/Chain18.lean)
by converting to `UInt32` before extracting the four bytes. The
[proof](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/vendor/hashsig-tools/HashSigTools/Proof/Chain18.lean) covers arbitrary
natural numbers, including inputs above `2^32 − 1`. On the test host LLVM
emitted `bswap` for the conversion to big-endian byte order.

We alternated old and new native kernels in one process on each of CPUs
4, 14, 19 and 25 of a shared x86-64 host. Each CPU ran 80 timed pairs of
8,192 dependent calls after two warm-ups. Outputs matched after every batch.
The table reports median thread CPU time per call and the median of
`1 − new / old` across the 320 pairs. The previous native build tuned only
the parallel kernels and used natural-number shifts for addresses.

| Operation | Previous (ns) | Current (ns) | Paired reduction |
| --- | ---: | ---: | ---: |
| Scalar Keccak-f | 814 | 706 | 14.2% |
| Scalar WOTS chain step | 863 | 764 | 12.1% |

For full native verification we alternated the two `benchVerify-native`
binaries for eight rounds on each of CPUs 3, 12, 21 and 29. Across two
valid fixtures the median of the 64 per-fixture timings fell from 123.6
to 107.2 µs. The median paired reduction was 6.2%, with per-core reductions
of 4.8–10.6%. All runs passed `--check`. The host was shared and load varied.

### Fused WOTS steps on AVX-512

These measurements compare the previous fixed three-step loop with the
fused version, including native compilation of `Fast.Chains3`. Both ran
on the same shared x86-64 VM with Lean 4.36.0. Each pair used one of
CPUs 4, 16, 22 and 25, alternating which binary ran first. For the chain,
leaf and block benchmarks each observation is a process median. For
key generation and signing each observation is one request to a warm
runner. The time columns are medians. Savings are the median of
`100 × (1 − fused / previous)` over paired observations.

| Operation | Previous | Fused | Savings | Fused faster |
| --- | ---: | ---: | ---: | ---: |
| 2,304 three-step chains | 735.83 µs | 605.96 µs | 16.6% | 16/16 |
| 32 prepared leaves | 1,023.97 µs | 1,053.76 µs | −5.9% | 3/8 |
| 1,024 leaves, retained tree | 29.01 ms | 25.60 ms | 9.7% | 7/8 |
| 1,024 leaves, single path | 29.51 ms | 25.47 ms | 11.6% | 7/8 |
| Reduced key generation, height 10 | 27.30 ms | 26.43 ms | 5.5% | 48/64 |
| Uncached signing, indices 0–63 | 48.86 ms | 48.15 ms | 1.3% | 41/64 |

The leaf result was sensitive to host load. The unchanged eight-leaf
control also slowed by 8.1% across processes. A separate check linked
both chain kernels into one executable and alternated them for 100
timed pairs per run. It checked all 32 leaves after every pair. In this
test the fused version saved 4.1% and won 15 of 16 runs.

The retained tree and single path each used 18,432 fewer Lean heartbeats
per 1,024-leaf block, two per group of eight chains. The block benchmarks
exclude the randomizer search. Signing includes it, so the change in total
signing time was smaller and less consistent. With the disposable zero
seed and message bytes 0 through 35, leanVM 0.23.0 matched the signing
fixture public key and all 64 signatures byte for byte.

#### Sharing the step boundary with WOTS recovery

The original fused key generator rebuilt eight address words from
consecutive chain indices at each step. [`Chains3.eight`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Fast/Chains3.lean)
now passes those indices to `runEight` once. The proof of
[`eight_eq`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/Chains3.lean) specializes `runEight_eq` to digit 0.
The portable four-way branch is unchanged.

The Lean helpers `inputs` and `transition` still accept consecutive
indices. The native runner no longer links the separate 19,310-byte
transition function. On the AVX-512 test host its text size fell by
20,628 bytes in total.
GNU `objdump -d -Mintel` showed 657 instructions referencing
`ZMMWORD PTR [rsp` in that function and 210 in the shared one. These
are static counts across all branches. Changing the LLVM register
allocator for this module gave no further consistent speedup.

We pinned the native `--chains` benchmark to CPUs 10, 12, 13 and 14.
We linked the two versions with the step boundary at matching offsets
of 0, 16, 32 and 48 bytes modulo 64, keeping the endpoint and round
functions fixed. Across 32 pairs per offset, the shared loop won 107 of
128 pairs. Median time for 2,304 chains fell from 547.01 to 526.84 µs.
The median paired saving was 3.27%. The unchanged general loop varied
by 0.19% on the same measure.

The regular native binaries gave the following results on the shared
VM. Times are medians. Savings are the median of `100 × (1 − shared /
separate)` across matched runs. The benchmark rows combine two runs of
32 pairs on the same CPUs. Both builds of the shared loop had identical
code and data in all loaded sections.

| Operation | Separate | Shared | Paired savings | Shared faster |
| --- | ---: | ---: | ---: | ---: |
| 2,304 three-step chains | 545.92 µs | 528.22 µs | 2.52% | 49/64 |
| Buffered verification | 45.96 µs | 46.34 µs | −0.18% | 31/64 |
| Batch verification per signature | 25.04 µs | 25.30 µs | −0.97% | 27/64 |
| Reduced key generation, height 10 | 22.41 ms | 22.58 ms | −0.77% | 87/192 |
| Stateless signing | 37.04 ms | 36.45 ms | 0.11% | 98/192 |

Verification used `--alignment` with 24 valid signatures. The last two
rows used warmed runners on CPUs 4, 16, 22 and 25, alternating order
for 48 pairs per CPU. Signing rebuilt the block for indices 0–191 of
the zero-seed fixture with message bytes 0–35. All paired outputs
matched. The faster loop did not yield an end-to-end speedup. A first
192-pair run also showed a small key generation slowdown (0.88%).

#### Reusing the 72 WOTS chain indices

Only the chain index goes into each of the eight words supplied to
[`runPacked`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Fast/Chains3.lean). The leaf index and public seed stay
in a separate header. For the nine groups starting at 0, 8, …, 64 the
compiler emits nine constant records. All leaves and trees share them.
Other starting indices still use the general conversion.
[`consecutiveAddresses_eq`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/Chains3.lean) proves that the
lookup agrees with that conversion for every natural number.

We compared height-10 key generation on CPUs 4, 16, 22 and 25 of the
shared AVX-512 VM. We kept the round and transition functions fixed
and placed `endpoints` at matching offsets of 0, 16, 32 and 48 bytes
modulo 64. Each offset used 128 warmed pairs with the zero seed.
The median paired time savings were 0.70%, 0.94%, 1.02% and 1.02%
respectively. The lookup won 301 of the 512 pairs.

With the regular native build, height-10 key generation saved 0.50%
and stateless signing saved 0.83% across 192 pairs each. We alternated
the runners on the same cores using the signing fixture and indices
0–191 described above. All outputs matched. The isolated `--chains`
benchmark was 0.77% slower, buffered verification was 1.06% slower and
batch verification was 0.96% slower in 32 pairs on CPUs 10, 12, 13
and 14. These small differences are sensitive to code placement and
load on the shared VM.

### WOTS chain and leaf benchmarks

The chain, leaf and block tables below predate fusion.

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 24 .lake/build/bin/benchVerify --chains
taskset -c 24 .lake/build/bin/benchVerify-native --chains
taskset -c 24 .lake/build/bin/benchVerify --leaves
taskset -c 24 .lake/build/bin/benchVerify-native --leaves
```

The [chain benchmark](Runner/Bench.lean) runs 288 groups of eight chains,
feeding each output back into the next group. It checks every prefix of
the first nine groups and each timed result against the general loop.
The table reports median microseconds for 2,304 chains over 100 rounds
after one warm-up. The timing order alternates each round.

| CPU | Build | General | Three steps |
| --- | --- | ---: | ---: |
| 2 | Native | 951 | 707 |
| 11 | Native | 912 | 709 |
| 24 | Native | 951 | 701 |
| 2 | Portable | 3,878 | 3,610 |
| 11 | Portable | 3,828 | 3,555 |
| 24 | Portable | 3,802 | 3,544 |

The leaf benchmark checks all leaves against individual generation,
including short tails, 135–137 byte SHAKE inputs, an unusual public seed
length and carries across each byte of the leaf index. The two eight-leaf
implementations run in alternating order. The prepared version shares
three address templates across the range and uses the fixed three-step
loop. Times are median microseconds for 32 leaves over 100 timed rounds.

| CPU | Build | Individual | Four | Eight | Prepared eight |
| --- | --- | ---: | ---: | ---: | ---: |
| 2 | Native | 2,214 | 1,731 | 1,482 | 735 |
| 11 | Native | 2,330 | 1,802 | 1,489 | 755 |
| 24 | Native | 2,278 | 1,777 | 1,483 | 757 |
| 2 | Portable | 4,953 | 4,879 | 4,654 | 4,009 |
| 11 | Portable | 5,048 | 4,967 | 4,729 | 4,029 |
| 24 | Portable | 5,042 | 5,013 | 4,722 | 4,063 |

### Merkle parent benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 15 .lake/build/bin/benchVerify --parents
taskset -c 15 .lake/build/bin/benchVerify-native --parents
python3 scripts/check_runners.py --runner fast --runner fast-native Tests/RetainedLevels.jsonl
```

This benchmark isolates the general four-way tree builder. The
[benchmark](Runner/Bench.lean) starts with 1,024 synthetic packed leaves.
It alternates the order of the scalar and batched builders and checks every
node outside the timers, including the block ending at leaf 4,294,967,295.
The table reports median microseconds for all 1,023 parents over 100 timed
blocks after one warm-up. WOTS leaf generation and randomizer search are
outside this measurement.

| Build | CPU 15 scalar | CPU 15 batched | CPU 24 scalar | CPU 24 batched |
| --- | ---: | ---: | ---: | ---: |
| Native | 1,118 | 289 | 1,453 | 356 |
| Portable | 1,016 | 748 | 1,081 | 773 |

### WOTS block benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 11 .lake/build/bin/benchVerify --block
taskset -c 11 .lake/build/bin/benchVerify-native --block
```

The [benchmark](Runner/Bench.lean) compares the original eight-leaf
generator and four-way parent builder with the two fused modes. Outside
the timers it compares every retained node with the parallel result and
checks the ten siblings of the selected path. The warm-up
uses the final block in the height-32 tree. Additional tests exercise
32-, 95-, 96- and 97-byte seeds at the last eight leaf indices.

Median milliseconds over 16 timed blocks on a shared AVX-512 host follow.
The order reverses on alternate calls. These figures exclude the randomizer
search. The control builds full levels with separate headers per leaf.
The two fused modes share the three templates and use the fixed chain loop.

| CPU | Build | Control | Retained | Single path |
| --- | --- | ---: | ---: | ---: |
| 2 | Native | 49.52 | 24.47 | 24.34 |
| 11 | Native | 47.99 | 25.08 | 24.61 |
| 24 | Native | 48.45 | 24.80 | 24.26 |
| 2 | Portable | 154.95 | 132.99 | 132.17 |
| 11 | Portable | 155.05 | 133.15 | 133.07 |
| 24 | Portable | 155.22 | 133.03 | 135.05 |

For the native warm-up, Lean counted 859,667 heartbeats for the control,
182,479 for the retained tree and 180,762 for a single path. With the
same three templates and the general chain loop the latter two counts
were 412,879 and 411,162. Heartbeats count allocation events without
weighting them by object size.

### Parallel tree construction

For complete trees of height 10 or more with an 18-byte public parameter,
[`BlockTree.parallel`](Fast/BlockTree.lean) launches 32 tasks. Each builds
a contiguous subtree using global leaf and parent addresses. For a signing
block that means 32 leaves per task. The caller joins matching levels in
index order and hashes the 32 roots into the top five levels. The task
count stays fixed as the tree grows. The runner still materializes all
levels, so full height-32 key generation has substantial memory costs.

The [tree proof](Proof/Fast/BlockTree.lean) establishes equality of every
level for arbitrary block origins and subtree heights. It uses Lean's
logical semantics for `Task.spawn` and `Task.get`. The [key generation
proof](Proof/Fast/Driver.lean) covers the public and secret keys, and
the [signing proof](Proof/Fast/SigningBlock.lean) covers the signature
and attempt count for every incoming cache and search limit. The compiled
tests exercise the runtime scheduler.

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
python3 scripts/check_signing_cache.py --runner fast-native
python3 scripts/bench_parallel.py --runs 48
```

The following table predates parallel randomizer search. The
[Linux benchmark](scripts/bench_parallel.py) pins the serial runner to
one CPU and gives the parallel runner the indicated CPU count and matching
`LEAN_NUM_THREADS`. On a shared AVX-512 VM each row used 48 pairs after
one warm-up, alternating runner order. Height-10 key generation used a
zero seed. Stateless signing used the first disposable signing fixture
at indices 0–47. All keys, signatures and attempt counts matched, and
the serial runner verified each signature outside the timers.

| CPUs | Keygen serial / parallel (ms) | Speedup | Sign serial / parallel (ms) | Speedup |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 21.53 / 23.55 | 0.92× | 33.84 / 34.92 | 0.95× |
| 2 | 22.02 / 23.80 | 0.94× | 32.93 / 32.72 | 0.95× |
| 4 | 22.51 / 9.40 | 2.48× | 33.20 / 21.04 | 1.64× |
| 8 | 21.91 / 4.79 | 4.60× | 32.14 / 15.49 | 2.07× |
| 16 | 21.68 / 3.27 | 6.78× | 33.48 / 14.14 | 2.34× |
| 32 | 23.34 / 3.05 | 7.94× | 37.64 / 18.95 | 2.38× |

Times are medians including JSON round trips. Speedups are medians of
the paired time ratios. The lowest signing time was at 16 CPUs. One
and two CPUs showed no reliable benefit. A signing cache hit skips tree
construction entirely, so these speedups apply to block rebuilds.

### Parallel randomizer search

With `--parallel`, signing and `randomizerTries` use the same
[search](Fast/Search.lean). A budget of at most 2,048 attempts stays
sequential. For larger budgets each window covers up to 65,536 consecutive
attempts. Each of up to 32 tasks searches 2,048 positions with the existing
eight-way loop. The caller handles a partial range at the end.

The runner waits for every task in a window and combines results in order
of increasing offset from the requested start. This preserves the first
hit even if the 144-bit randomizer wraps around or a later task finishes
first. The next window runs only if the current one has no hit. The
reported `tries` counts attempts through the first hit or exhaustion.
Speculative work later in the same window consumes CPU time and can make
short searches slower.

[`randomizerTriesUsing_eq`](Proof/Fast/Search.lean) proves equality to
the sequential search for every base, start and budget. The
[signing proof](Proof/Fast/SigningBlock.lean) applies that result with
any valid incoming cache. The proof uses the existing sequential
refinement, whose byte-weight lookup uses Lean's `Array.getElem_ofFn`
and hence `Classical.choice`. The [runner test](scripts/check_signing_cache.py)
checks two hits in one window, hits on both sides of task and window
boundaries, exhaustion and wraparound.

These measurements predate overlap and isolate the search change. Both native runners
used `--parallel` with the same CPU allocation. The earlier runner only
parallelized tree construction. Each measurement used 48 matched pairs
on the shared AVX-512 VM, alternating order with the same disposable
fixture at indices 0–47. The cache runs warmed the block at index 1,023
before timing. Each signature and attempt count matched, and each
signature verified. Times are medians in milliseconds including JSON
round trips. Speedups are medians of the paired ratios.

| CPUs | Rebuild, serial / parallel search | Speedup | Cache hit, serial / parallel search | Speedup |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 35.91 / 42.70 | 0.83× | 10.73 / 18.00 | 0.54× |
| 2 | 31.00 / 27.65 | 1.06× | 11.31 / 12.40 | 0.86× |
| 4 | 19.88 / 14.22 | 1.40× | 10.68 / 7.19 | 1.50× |
| 8 | 15.97 / 9.03 | 1.73× | 10.96 / 4.61 | 2.39× |
| 16 | 16.71 / 6.74 | 2.31× | 10.68 / 3.77 | 3.15× |
| 32 | 13.96 / 5.90 | 2.70× | 11.72 / 3.03 | 3.64× |

Use the sequential default on one or two CPUs. In a separate comparison
against that default, 32-CPU stateless signing took 6.07 ms versus
35.45 ms on one CPU, a median paired speedup of 5.75×.

### Overlapping search and tree construction

When signing needs a new block, `--parallel` queues the 32 subtrees,
starts the randomizer search on the caller, then collects the subtrees
in address order and builds the top five levels. The search and tree
share the Lean task pool. This applies to stateless signing and cache
misses with the full 2³²-attempt budget, 18-byte parameter and root,
and 32-byte seed.

A cache hit skips tree construction. Smaller budgets and unusual key
lengths keep search first so exhaustion can skip the entire build.
If the full budget runs out during overlap, the runner finishes the
tree work, discards the new block and keeps the previous cache.
[`SigningBlock.prepare_eq`](Proof/Fast/SigningBlock.lean) proves that
the search result, attempt count and selected block agree with searching
first. It uses [`BlockTree.parallelWith_eq`](Proof/Fast/BlockTree.lean).

Both native runners already parallelized search and tree construction.
The earlier runner finished the search before starting the tree. Each
row uses 96 matched pairs per measured mode on the shared AVX-512 VM,
with identical CPU masks and thread counts. After warming at index 1,023,
the runners alternated order at indices 0–95. All signatures and attempt
counts matched, and every signature verified outside the timer. Times
are median milliseconds including JSON round trips. Speedups are medians
of paired time ratios.

| CPUs | Rebuild, before / after | Speedup | Faster rebuilds | Cache hit, before / after | Speedup |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 40.010 / 41.283 | 0.98× | 32/96 | — | — |
| 2 | 23.621 / 23.903 | 1.02× | 63/96 | — | — |
| 4 | 12.994 / 12.388 | 1.05× | 72/96 | 6.476 / 6.538 | 1.01× |
| 8 | 8.441 / 7.903 | 1.06× | 73/96 | 4.001 / 4.175 | 1.01× |
| 16 | 7.171 / 6.391 | 1.11× | 85/96 | 2.985 / 2.945 | 1.00× |
| 32 | 5.779 / 4.975 | 1.14× | 82/96 | 2.690 / 2.703 | 1.01× |

Set `PREVIOUS` to the parallel runner that performed the two phases in
sequence. Omit `--baseline "$PREVIOUS"` to compare with the current
sequential mode on one CPU.

```sh
python3 scripts/bench_parallel.py --runs 96 --cores 1 2 4 8 16 32 --baseline "$PREVIOUS"
python3 scripts/bench_parallel.py --runs 96 --cores 4 8 16 32 --baseline "$PREVIOUS" --cache-block
```

### Key generation and signing benchmark

The benchmark uses a zero seed and the 36 message bytes 0 through 35. It needs
PyCryptodome to prepare the pruned signing key for leaves 0–1023 using `evm/xmss.py`.
This setup runs outside the timers. Each sample signs at a fresh index, starting at zero.
By default `signBounded` uses the full attempt budget and rebuilds the 1,024-leaf block.

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native
PYTHONPATH=vendor/hashsig-tools/python taskset -c 25 python3 -m hashsig_tools.benchmark xmss \
  --runner .lake/build/bin/fast-native --runs 12 --keygens 9 --leanvm .lake/libleanvm.so
```

Add `--cache-block` to report the first signature and subsequent signatures separately.

We compared the previous and current runners on CPUs 2, 11, 24, 19, 26
and 30 of a shared AVX-512 host, in two groups of three pinned cores.
Both runners used fused block construction and shared all three templates.
The current runner specializes the three chain steps. After a warm-up,
each runner generated 24 reduced keys and signed at indices 0–23 on
each CPU. We alternated runner order and checked that keys, signatures
and attempt counts matched.

Times are pooled wall-clock medians in milliseconds. The final column
is the median of `1 − current / previous` across 144 matched pairs per
row. It can differ from the ratio of the two medians, particularly for
signing where search costs vary by index.

| Operation | Build | Previous | Current | Median paired reduction |
| --- | --- | ---: | ---: | ---: |
| Height-10 key generation | Native | 39.31 | 25.60 | 34.07% |
| Stateless signing | Native | 63.35 | 38.74 | 28.09% |
| Height-10 key generation | Portable | 140.00 | 132.52 | 5.06% |
| Stateless signing | Portable | 203.88 | 196.70 | 4.27% |

In separate comparisons with leanVM 0.23.0, both Lean signing modes matched
the pruned fixture public key and all 12 signatures after accounting for
leanVM's four-byte index prefix. Times are medians in milliseconds for
nine key generations and 12 stateless signatures per CPU. Signing times depend on the index and shared machine load.

| Operation | Lean native CPU 19 | leanVM CPU 19 | Lean native CPU 26 | leanVM CPU 26 |
| --- | ---: | ---: | ---: | ---: |
| Key generation, 1,024 leaves | 24.5 | 29.8 | 23.8 | 32.2 |
| Stateless signing | 38.0 | 39.5 | 38.9 | 43.8 |

Lean generates a height-10 tree. The leanVM pruned generator binds a range
and fills the remaining levels of a height-32 tree with surrogates. Signing
uses the Python pruned fixture for Lean and the corresponding leanVM key.

With `--cache-block`, Lean took 79.7 ms on CPU 19 and 92.6 ms on CPU 26
for index 0, which required 478,512 attempts. Subsequent signatures at
indices 1–11 reused the block and took medians of 11.3 and 11.4 ms,
respectively. The stateless comparison above includes the block rebuild.

Omit `--runner` to measure the portable build.
Use an available core and the leanVM 0.23.0 library built above. Omit `--leanvm` for Lean
alone or pass `--runner PATH` to time an earlier binary. The Lean timings include a JSON
round trip to a warmed process. The script calls leanVM through its C ABI. These small
samples are indicative. The native verification benchmark below times Lean without JSON.

### Verification benchmark

```sh
PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.native --bench
taskset -c 11 .lake/build/bin/benchVerify-native Tests/VerificationCorpus.jsonl --check
```

Use `lake build benchVerify` and `.lake/build/bin/benchVerify` for the portable build.
Use an idle CPU available to the process. The report gives native reference and fast medians, the
packed permutation time, and separate clocks for the digest, chain endpoints, WOTS compression,
and authentication path. The `fast` column times the runner's list API.
The phase clocks keep recovery and compression separate for diagnosis.
Both end-to-end columns use fused preparation. The `buffered` column times `Fast.verifyBuffer`
with the array prepared before timing. The benchmark checks both entry points
on valid fixtures and checks the buffer entry point on negative verification
fixtures. The `--check` budget still applies to the list API.

The scalar reference uses 112 permutations per valid signature. The digest
takes one, WOTS chains take 69, WOTS compression takes ten, and Merkle
parents take 32. The SIMD verifier also computes duplicate results in
unused lanes of partial batches.

The following commands check eight-way recovery at starting digits
0 through 4 on both builds, all partial batch sizes, signature node
reads of lengths 0–18 at offsets 0–17, exact and oversized input lengths,
truncated WOTS and sibling ranges, offsets up to `USize.size` and paths that
exercise each of the 32 index bits. They also compare every indexed digit
with the list decoder on 256 successive Keccak outputs.

```sh
.lake/build/bin/benchVerify --recovery
.lake/build/bin/benchVerify-native --recovery
```

#### Keccak function alignment

[`bench_alignment.py`](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/scripts/bench_alignment.py) tests whether the
address of one Keccak round function affects XMSS verification. Run
from `formal/` on Linux x86-64 with Python 3.12 or later, GNU `readelf`
and the Lean toolchain. Pick available CPU numbers. The linker experiment
needs about 2 GB of temporary space and permission to run binaries there.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
python3 scripts/bench_alignment.py /tmp/xmss24.jsonl --cores 10 12 13 14
python3 scripts/bench_alignment.py /tmp/xmss24.jsonl --native --cores 4 16 22 25
```

The script captures the benchmark link with `LLD_REPRODUCE` and checks
that replaying it gives an identical executable. It then places the
scalar `fourRounds` and the larger of the two eight-way round functions
in a separate section. On this host the eight-way body was `pairRounds`
for portable and `eightRounds` for native. The control aligns both to
64 bytes. Each variant moves just one entry point by 16, 32 or 48 bytes.
Padding keeps the next function fixed. The script checks the addresses
and sizes of all defined ELF function symbols for each layout.
The original executable (`stock`) is an additional comparison because
moving the kernels to a new section also changes other addresses.

[`--alignment FILE`](Runner/Bench.lean) times 256 consecutive permutations
on each of eight inputs, first as independent scalar states and also as
an interleaved group. It compares all 25 lanes of each result outside the
timer. It also checks the fixture's expected results and times buffered
and batch verification on the valid subset, which must contain a positive
multiple of eight signatures. Each process reports medians of 51 samples
after warm-up, alternating the execution order. Each `--pairs` iteration
runs all layouts in shuffled order and then in reverse on the same core.
The summary reports microseconds per permutation or signature and median
percentage savings against the aligned control within each pass.

On a shared AVX-512 VM, two sweeps per build gave 32 passes per layout
with 24 valid signatures. The portable sweeps used CPUs 10, 12, 13, 14
and 17, 19, 21, 23. The native sweeps used CPUs 2, 6, 9, 15 and
4, 16, 22, 25. Rebuilding the native benchmark produced identical bytes.
The table gives median paired time savings for the function moved and
for buffered verification. Negative values mean slower execution.

| Function moved | Offset | Native kernel | Native verify | Portable kernel | Portable verify |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scalar | 16 | −2.21% | +0.10% | −1.21% | +0.42% |
| Scalar | 32 | −1.78% | −1.38% | −0.69% | +0.13% |
| Scalar | 48 | −2.70% | −0.81% | +1.25% | +2.46% |
| Eight-way | 16 | +0.39% | −2.12% | +1.73% | +0.51% |
| Eight-way | 32 | −1.82% | −0.96% | −0.01% | +1.15% |
| Eight-way | 48 | −0.60% | −0.54% | +3.08% | +3.21% |

The aligned native scalar kernel beat offsets 16 and 48 in 24 of 32
passes each. Buffered verification won only 16 and 19 of those passes.
Against the original executable, aligning both kernels won 17 of 32
native and 16 of 32 portable verification comparisons. Even the kernel
that stayed in place showed timing variation.

As a separate check, recompiling the scalar Keccak module with
`-falign-functions=64` also moved other functions. Over 32 alternating
pairs, buffered verification took 7.17% longer on native and 0.86% less
time on portable. These results do not support changing the build flags.

#### Sharing the seed between the digest and verification headers

`--digest-seed` compares two buffered verifiers without a cache. The
control reads the seed bytes for the digest and packs them again for
the headers. The new verifier decodes the seed once. The benchmark checks
both against every expected result, then compares the digests after
changing each public key byte and each randomizer byte individually.
For the early rejection measurement it flips the low bit of the first
randomizer byte and keeps only signatures that fail the digest weight check.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --digest-seed /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --digest-seed /tmp/xmss24.jsonl
```

Use `--count 120` for the larger fixture. Each run alternated the two
verifiers over 200 timed pairs after warm-up, pinned to CPU 4, 16, 22
or 25 on a shared AVX-512 host. Times are medians per signature across
runs. Savings are the median of the percentage reductions calculated
within each run.

| Operation | Signatures | Reread µs | Shared µs | Paired savings | Shared faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native wrong weight | 24 | 1.947 | 1.765 | 9.72% | 16/16 |
| Native valid | 24 | 49.35 | 49.24 | 0.55% | 11/16 |
| Portable wrong weight | 24 | 1.925 | 1.741 | 9.22% | 16/16 |
| Portable valid | 24 | 81.31 | 81.12 | 0.76% | 14/16 |
| Native wrong weight | 120 | 2.012 | 1.798 | 9.70% | 8/8 |
| Native valid | 120 | 50.58 | 50.09 | 0.81% | 7/8 |
| Portable wrong weight | 120 | 2.052 | 1.844 | 9.39% | 8/8 |
| Portable valid | 120 | 86.66 | 86.36 | 0.35% | 5/8 |

For 24 signatures with the wrong weight, both builds dropped from
626 to 554 Lean heartbeats. For 24 valid signatures the native build
dropped from 7,020 to 6,804 and the portable build from 8,932 to 8,716.
This saves three allocation events per wrong-weight rejection and nine
per valid verification.

The early rejection gain was consistent. Full verification showed
mixed results. In 44 pairs of separate processes running the previous
and current executables on the same core, the buffered column of
`--cached` with 24 valid signatures was 1.34% slower in the native build
(16/44 faster) and 0.40% slower in the portable build (21/44 faster).
For comparison, the previous verification path in `--seed` was flat
in native runs and 0.75% slower in portable runs across 28 pairs.
Some runs overlapped other benchmarks on this shared host. These
measurements do not establish a speedup for valid signatures across builds.

#### Sharing the seed across verification headers

`--seed` compares three separate calls to `verifyHeader` with one
`readVerifySeed` and three calls to `VerifySeed.header`. The header
measurement starts with the seed and index. The full verification
measurement starts with the public key, index, message and signature
buffer and uses no cache. Both versions use the packed root and read
the seed separately for the digest to isolate header construction.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --seed /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --seed /tmp/xmss24.jsonl
```

The benchmark checks every expected result before timing valid inputs.
It also compares all 25 lanes of each header for each of the 18 seed
byte positions set to `0xff` in an otherwise zero seed, at indices
`0`, `0x01234567`, `0x89abcdef` and `0xffffffff`.

Each run alternated the implementations over 200 timed pairs after
warm-up on one pinned core of a shared AVX-512 host. The 24-signature
runs used CPUs 4, 16, 22 and 25. For the larger fixture, generated with
`--count 120`, four runs used those cores and eight more used CPUs
2, 6, 9 and 15. Times are medians across runs. Savings are the median
of each run's percentage reduction.

| Operation | Signatures | Separate µs | Shared µs | Paired savings | Shared faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native headers | 24 | 0.611 | 0.212 | 64.84% | 16/16 |
| Native verification | 24 | 50.11 | 49.28 | 1.16% | 14/16 |
| Portable headers | 24 | 0.594 | 0.211 | 64.30% | 16/16 |
| Portable verification | 24 | 87.93 | 86.87 | 1.35% | 15/16 |
| Native headers | 120 | 0.662 | 0.242 | 63.40% | 12/12 |
| Native verification | 120 | 55.40 | 55.40 | 0.69% | 9/12 |
| Portable headers | 120 | 0.754 | 0.291 | 63.01% | 12/12 |
| Portable verification | 120 | 93.27 | 93.22 | −0.14% | 5/12 |

For 24 signatures, constructing all three headers took 242 Lean
heartbeats, down from 578. Full verification fell from 7,308 to 7,020
in the native build and from 9,220 to 8,932 in the portable build.
That saves 12 allocation events per signature in both builds.

I also rotated three executables on the same core using the buffered
column of `--cached` with 24 signatures. These were the previous build,
a trial that inlined WOTS recovery and the final build that calls
`recoveredWithHeaders` separately. The separate function reduced the
compiled size of `verifyBuffer` from 3,328 to 2,365 bytes on this host.
Against the previous build, the final executable saved a median 1.83%
in native runs (13/24 faster) and 0.73% in portable runs (12/24 faster).
Header construction improved consistently. The smaller change in full
verification was difficult to distinguish from run-to-run variation.

#### Decoding the public root once

`--root` includes public key decoding in both the digest and full
uncached verification times. The control splits the key with `take` and
`drop`. Both versions read the randomizer from the signature buffer.
Before timing valid signatures, the benchmark checks all expected results
and compares both readers after changing each of the 36 public key bytes
individually in the first valid input.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --root /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --root /tmp/xmss24.jsonl
```

Use `--count 120` when generating the larger fixture. Each run alternated
the two readers over 200 timed pairs after warm-up, pinned to CPU 4, 16,
22 or 25 on a shared AVX-512 host. Times are medians per signature across
runs. Savings are the median of the percentage reductions calculated
within each run, so they can differ from the ratio of the two medians.

| Operation | Signatures | Split µs | Packed µs | Paired savings | Packed faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native digest | 24 | 2.20 | 1.60 | 27.46% | 16/16 |
| Native verification | 24 | 48.63 | 47.64 | 2.04% | 15/16 |
| Portable digest | 24 | 2.29 | 1.64 | 27.88% | 16/16 |
| Portable verification | 24 | 87.11 | 84.76 | 1.63% | 14/16 |
| Native digest | 120 | 2.51 | 1.77 | 29.62% | 4/4 |
| Native verification | 120 | 52.10 | 50.90 | 2.31% | 4/4 |
| Portable digest | 120 | 2.42 | 1.73 | 28.56% | 4/4 |
| Portable verification | 120 | 88.17 | 87.44 | 1.17% | 4/4 |

For 24 signatures the digest cost fell from 1,178 to 626 Lean heartbeats
in both builds. Full verification fell from 7,932 to 7,308 in the native
build and from 9,844 to 9,220 in the portable build, saving 26 allocation
events per signature against the split control.

Separate processes gave noisier results. Alternating the previous and
current executables on the same core with 24 signatures, the buffered
column of `--cached` improved by a median 0.30% in the native build
(9 of 16 pairs) and 1.43% in the portable build (10 of 16 pairs).
The small full-verification savings are sensitive to host load.

#### Reading the randomizer directly from the signature

`--randomizer` compares copying the randomizer into a byte list with
reading it directly from the signature buffer. The digest measurement
starts with the public seed and root already separated. The verification
measurement includes input checks, key splitting, WOTS recovery and the
authentication path, without a cache. Both verifiers check every expected
result before timing valid signatures. `--weights` also tests changes to
each randomizer byte and the first WOTS byte against the list hash.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --randomizer /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --randomizer /tmp/xmss24.jsonl
```

Each run alternated the readers over 200 timed pairs after warm-up on
CPU 4, 16, 22 or 25 on a shared AVX-512 host. Times are medians in
microseconds per signature. Savings are the median percentage saved
within a run. Use `--count 120` for the larger fixture.

| Operation | Signatures | Copied µs | Direct µs | Paired savings | Direct faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native digest | 24 | 2.13 | 1.70 | 20.01% | 16/16 |
| Native verification | 24 | 50.91 | 50.11 | 1.02% | 14/16 |
| Portable digest | 24 | 2.15 | 1.75 | 18.57% | 16/16 |
| Portable verification | 24 | 81.65 | 80.86 | 0.46% | 15/16 |
| Native digest | 120 | 2.32 | 1.84 | 22.19% | 4/4 |
| Native verification | 120 | 55.43 | 55.28 | 0.99% | 3/4 |
| Portable digest | 120 | 2.23 | 1.82 | 19.19% | 4/4 |
| Portable verification | 120 | 88.88 | 88.55 | 0.36% | 2/4 |

For 24 signatures the digest cost fell from 1,250 to 722 Lean heartbeats
in both builds. Complete verification saved the same 22 allocation events
per signature, dropping from 8,412 to 7,884 heartbeats in the native build
and from 10,324 to 9,796 in the portable build.

The digest improved more consistently than complete verification.
Alternating the previous and current executables on the same core with
24 signatures, the buffered column of `--cached` was 1.07% faster in
the native build and 0.36% faster in the portable build. Both won 9 of
16 pairs.

#### Reading WOTS digits directly from the digest

`--digits` compares the list and packed readers. Preparation starts
from the message digest and includes digit decoding, grouping, chain
recovery and packing. The benchmark checks all ten compression blocks
and the offset of the first sibling outside the timer. It then measures
complete buffered verification without a cache.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --digits /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --digits /tmp/xmss24.jsonl
```

Each run alternated the readers over 200 timed pairs after warm-up on
CPU 4, 16, 22 or 25 on a shared AVX-512 host. Times are medians in
microseconds per signature. Savings are the median percentage saved
within a run. The larger fixture uses `--count 120`.

| Operation | Signatures | List µs | Packed µs | Paired savings | Packed faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native preparation | 24 | 15.97 | 15.51 | 3.41% | 16/16 |
| Native verification | 24 | 50.96 | 49.69 | 1.98% | 15/16 |
| Portable preparation | 24 | 49.28 | 48.93 | 0.48% | 12/16 |
| Portable verification | 24 | 84.14 | 83.76 | 0.53% | 12/16 |
| Native preparation | 120 | 16.87 | 16.17 | 4.30% | 4/4 |
| Native verification | 120 | 53.78 | 52.91 | 1.60% | 3/4 |
| Portable preparation | 120 | 55.98 | 55.54 | 1.09% | 4/4 |
| Portable verification | 120 | 91.26 | 91.42 | −0.01% | 2/4 |

For 24 signatures, complete verification dropped from 10,140 to 8,412
Lean heartbeats in the native build and from 12,052 to 10,324 in the
portable build. Both saved 72 allocation events per signature. The
portable end-to-end timing difference was small and varied by run.

As a separate check, we alternated the previous and current executables
on the same CPU with 24 signatures. In the buffered column of `--cached`,
the new native executable was 1.45% faster (12 wins in 16 pairs). The
portable executable was 0.19% slower (8 wins in 16 pairs).

#### Reading WOTS nodes in pairs

`--wots` compares the original per-node reader with one range check and
36 pairs of reads. The grouping measurement starts with the digits and
signature buffer. The benchmark checks the contents and order of all
four groups, the chain addresses and the first sibling offset outside
the timed region. The second measurement includes complete buffered
verification without a cache.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --wots /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --wots /tmp/xmss24.jsonl
```

Each run alternated the readers in the same process for 200 timed pairs
after warm-up, pinned to CPU 4, 16, 22 or 25 on a shared AVX-512 host.
Times are median microseconds per signature. Savings are the median
percentage saved within a run. Use `--count 120` for the larger fixture.

| Operation | Signatures | Per node µs | Pairs µs | Paired savings | Pairs faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native grouping | 24 | 3.02 | 2.40 | 21.30% | 16/16 |
| Native verification | 24 | 52.37 | 51.03 | 2.12% | 16/16 |
| Portable grouping | 24 | 3.00 | 2.46 | 18.25% | 16/16 |
| Portable verification | 24 | 82.61 | 81.84 | 0.88% | 13/16 |
| Native grouping | 120 | 5.27 | 4.62 | 11.32% | 4/4 |
| Native verification | 120 | 53.38 | 53.13 | 0.99% | 4/4 |
| Portable grouping | 120 | 5.06 | 4.53 | 10.35% | 4/4 |
| Portable verification | 120 | 88.45 | 88.08 | 0.57% | 3/4 |

Both readers keep the nodes in lists until chain recovery. Complete
verification used the same number of Lean heartbeats with either reader
on 24 signatures, 10,164 in the native build and 12,076 in the portable
build.

The grouping improvement was consistent. The end-to-end change was
small enough that separate processes gave mixed results. Alternating the
previous and current binaries on the same core with 24 signatures, the
buffered column of `--cached` was 0.5% slower in the native build (17 wins
in 36 pairs) and 0.5% faster in the portable build (6 wins in 12 pairs).

#### Fused recovery for variable-length chains

On an AVX-512 VM with Lean 4.36.0, a temporary benchmark linked the
previous eight-way recovery loop and the fused loop in one executable.
It alternated their order for 200 timed pairs after warm-up. It compared
all ten prepared blocks and the path offset outside the timer, then
checked that both complete buffered verifiers accepted each signature.
Preparation includes reading, grouping, hashing and packing the WOTS
nodes. Complete verification also checks the inputs, message digest,
WOTS compression and authentication path.

Each run used a single CPU from 4, 16, 22 and 25. Times are medians of
run medians in microseconds per signature. Savings are the median of
`100 × (1 − fused / previous)` over paired runs.

| Operation | Signatures | Previous µs | Fused µs | Savings | Fused faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| WOTS preparation | 24 | 18.32 | 15.90 | 13.6% | 16/16 |
| Buffered verification | 24 | 53.72 | 51.07 | 4.5% | 16/16 |
| WOTS preparation | 120 | 19.54 | 17.10 | 12.7% | 4/4 |
| Buffered verification | 120 | 58.12 | 55.79 | 4.0% | 4/4 |

For the 24-signature preparation pass, Lean counted 8,973 heartbeats
before fusion and 6,468 after it. The fixed three-step key generation
benchmark changed by 0.3% over 16 paired runs. The native instructions
for its two main functions matched after accounting for link addresses.
The 120 signatures and the test public key matched leanVM 0.23.0.

A separate comparison alternated the previous and current native
`--batch` binaries on the 24-signature set. Individual verification
saved 3.3% in this test and won 10 of 16 pairs. Batch verification
fell from 35.32 to 32.74 µs per signature, saving 7.8% within pairs
and winning 14 of 16. The separate processes were more sensitive to
host load. To exercise these paths with the current binary, run

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --batch /tmp/xmss24.jsonl
```

The recovery measurements below predate the eight-way step fusion.

#### Mixed-length WOTS batches

The default verifier keeps the three unfinished chain groups separate.
The [experimental scheduler](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Fast/MixedRecover.lean) checks whether the
three-step group has one to three chains left over modulo eight. It takes
that many chains from the front, advances them by one or two steps, and
finishes them in spare lanes of the corresponding shorter group. It only
moves chains when the receiving batch can keep its width. The
[Lean proof](https://github.com/alexanderlhicks/lean-xmss-faster/blob/2db0ad379d14/formal/Proof/Fast/MixedRecover.lean) establishes equality of all
three endpoint lists, the prepared blocks and path cursor, and the final
verification result. The experiment is linked only into the benchmark.

Run `--mixed` alone to check all 512 combinations of group sizes modulo
eight. With a corpus it checks the expected results, then times just the
valid inputs. Preparation includes reading the signature nodes, running
the chains and packing the compression blocks. Complete verification
also includes the input checks, message digest, compression and path.

```sh
python3 scripts/verification_inputs.py --count 120 > /tmp/xmss120.jsonl
for b in .lake/build/bin/benchVerify .lake/build/bin/benchVerify-native; do
  "$b" --mixed
  taskset -c 16 "$b" --mixed /tmp/xmss120.jsonl
done
```

On leaves 0–119 of the disposable key, 19 signatures moved chains to the
two-step group and nine moved them to the one-step group. Counting the
active batch widths, including padding and scalar work, the eight-lane
schedule processed 8,998 chain hashes versus 9,057 for separate groups.
Both require 8,280 useful hashes. The reduction in total work was under 1%.

We pinned each run to one of CPUs 4, 16, 22 and 25 on a shared AVX-512
host. Each run alternated the schedules for 200 timed samples after
warm-up. The table gives the median percentage change in elapsed time
within pairs. Negative values mean the mixed schedule took less time.

| Build | Runs | Preparation | Buffered verification | Mixed verification faster |
| --- | ---: | ---: | ---: | ---: |
| Native | 8 | −0.24% | −0.38% | 6/8 |
| Portable | 4 | +0.83% | +0.75% | 0/4 |

The small native difference varied with host load and the portable build
slowed down in every run. These results do not justify switching the
default verifier.

#### Packing endpoints during recovery

`--fused` compares the ordered list with direct packing on the same valid
signatures. Preparation starts with precomputed digits and ends when all
ten blocks are ready. The benchmark checks every lane and the path offset
outside the timer. The second pair measures complete buffered verification
without a cache, including the digest, compression and path hashes.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --fused /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --fused /tmp/xmss24.jsonl
```

On a shared AVX-512 host, each build ran six times on each of CPUs 4, 16,
22 and 25. Each run alternated the methods for 200 timed samples after
warm-up. Times are medians per signature over batches of 24. Reductions
are medians of the percentage change within each run.

| Operation | Ordered list µs | Fused µs | Paired reduction | Fused faster |
| --- | ---: | ---: | ---: | ---: |
| Native WOTS preparation | 20.84 | 19.76 | 5.1% | 24/24 |
| Native buffered verification | 66.42 | 65.60 | 1.8% | 20/24 |
| Portable WOTS preparation | 63.00 | 61.71 | 2.3% | 22/24 |
| Portable buffered verification | 116.96 | 114.72 | 0.7% | 20/24 |

Full verification used the same number of Lean heartbeats with both
methods. Lean can reuse list cells when merging the groups. The timing
gain is small and varies with host load.

#### Grouping WOTS values while reading

With a corpus argument, `--recovery` compares reading all 72 nodes before
grouping them with grouping during decoding. Both methods start with
prepared headers, digits and signature buffers. The benchmark checks
every endpoint and the offset of the first sibling outside the timed
region. Without a file, `--recovery` also exercises missing and extra
digits, incomplete batches and both the list and buffer readers.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 11 .lake/build/bin/benchVerify --recovery /tmp/xmss24.jsonl
taskset -c 11 .lake/build/bin/benchVerify-native --recovery /tmp/xmss24.jsonl
```

On a shared AVX-512 host, we pinned one process at a time to CPUs 4, 16,
22 and 25. Each run alternated the order of the methods for 200 timed
samples after a warm-up, dividing each median by 24 signatures. A separate
local benchmark linked the old and new buffered verification code in one
process, with no path caching. The percentages are medians of the change
within each pair. The time columns are separate medians.

| Operation | Runs | Previous µs | Direct µs | Paired reduction |
| --- | ---: | ---: | ---: | ---: |
| Native WOTS recovery | 24 | 26.88 | 24.09 | 11.9% |
| Portable WOTS recovery | 12 | 60.81 | 58.45 | 4.8% |
| Native buffered verification | 36 | 78.50 | 72.36 | 5.7% |
| Portable buffered verification | 12 | 115.02 | 108.75 | 2.2% |

For the 24-signature recovery pass, Lean counted 10,433 versus 8,201
heartbeats in the native build and 9,846 versus 7,609 in the portable
build. Heartbeats count allocation events regardless of object size.

Native buffered verification improved in 33 of the 36 paired runs.
With the two versions timed in separate processes, the buffered column
of `--cached` showed only a 0.4% paired reduction over 12 runs and varied
widely with host load. The isolated recovery improvement was more
consistent than the end-to-end change. The older measurements below
predate direct WOTS grouping.

#### Checking the sibling range once

`--siblings` compares the per-node reader with `climbBuffer` on identical
signatures. Both use the same parent block and three-lane output. The
benchmark checks the roots against the public keys outside the timed
region, then compares complete buffered verification without a cache.
The cached verifier uses the same range check separately for the lower
and upper paths. The eight-way path kernel is unchanged.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --siblings /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --siblings /tmp/xmss24.jsonl
```

For 24 signatures the path benchmark dropped from 842 to 74 Lean
heartbeats on both builds. Complete verification saved the same 768
allocation events, one per sibling. All 32 parent hashes still run.

Each run alternated the readers over 200 timed pairs after warm-up on
one of CPUs 4, 16, 22 and 25 on a shared AVX-512 host. Times are medians
in microseconds per signature. Savings are the median percentage saved
within each run. The larger fixture uses `--count 120`.

| Operation | Signatures | Per node µs | Whole range µs | Paired savings | Whole range faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native path | 24 | 20.06 | 19.50 | 2.30% | 16/16 |
| Native verification | 24 | 49.79 | 49.22 | 1.07% | 15/16 |
| Portable path | 24 | 21.94 | 21.56 | 2.23% | 16/16 |
| Portable verification | 24 | 83.41 | 82.84 | 0.70% | 14/16 |
| Native path | 120 | 19.83 | 19.47 | 1.68% | 4/4 |
| Native verification | 120 | 51.31 | 50.84 | 1.21% | 4/4 |
| Portable path | 120 | 22.09 | 21.64 | 1.78% | 4/4 |
| Portable verification | 120 | 84.32 | 83.73 | 0.61% | 4/4 |

#### Three-lane output for authentication paths

Each scalar [path step](Fast/VerifyPath.lean) consumes the first 18 bytes
of a Keccak output. It rebuilds the next padded input from the header,
address, node and sibling. The [terminal permutation](vendor/hashsig-tools/HashSigTools/Fast/Keccak.lean)
runs all 24 rounds and keeps three lanes, clearing the other 22. In the
last round, all five column parities are still needed. Projecting the
output inside the last four rounds lets Lean omit 20 rotations and 22
chi outputs in the generated C. Intermediate sponge states and the
eight-way path kernel still use full permutations.

[`permuteThree_eq`](vendor/hashsig-tools/HashSigTools/Proof/Keccak.lean)
proves equality to the first three lanes of the full permutation with
the rest zeroed. [`climbPacked_eq`](Proof/Fast/VerifyPath.lean) proves
that the loop computes the same node at every path length.

`--recovery` checks the projection on 256 successive states. The
`--final` benchmark compares the same packed path loop with the full
and three-lane output, checking roots outside the timed interval. It
then compares complete buffered verification without a path cache.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify --final /tmp/xmss24.jsonl
taskset -c 16 .lake/build/bin/benchVerify-native --final /tmp/xmss24.jsonl
```

On a shared AVX-512 host, each run was pinned to CPU 4, 16, 22 or 25.
The benchmark alternated the two methods for 200 timed samples after
warm-up. Times are medians in microseconds per signature. The paired
reduction is the median percentage saved within a run. Negative values
indicate a slowdown. The larger input set uses `--count 120`.

| Operation | Signatures | Full µs | Three lanes µs | Paired reduction | Three lanes faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| Native path | 24 | 22.86 | 22.19 | +2.24% | 30/32 |
| Native verification | 24 | 65.26 | 63.64 | +0.05% | 18/32 |
| Portable path | 24 | 24.02 | 23.50 | +1.82% | 11/12 |
| Portable verification | 24 | 93.24 | 93.12 | +0.34% | 7/12 |
| Native path | 120 | 24.14 | 23.75 | +1.64% | 3/4 |
| Native verification | 120 | 68.84 | 67.89 | +1.85% | 3/4 |

The path improvement was more consistent than the change in complete
verification. The earlier node-versus-packed measurements below predate
this specialization.

#### Packed authentication paths

The path benchmark prepares the leaves outside the timed region. It
compares the node-by-node and packed loops on the same buffers and checks
every result against its public root. With PyCryptodome installed and the
native binaries built, use an available CPU to run the following commands.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 11 .lake/build/bin/benchVerify --paths /tmp/xmss24.jsonl
taskset -c 11 .lake/build/bin/benchVerify-native --paths /tmp/xmss24.jsonl
```

For full independent verification, a separate local benchmark linked the
previous and new buffered implementations into one process. It includes
the changes to parent block construction and root comparison. Both tests
used 24 valid signatures, alternated the order of the methods and recorded
200 samples after one warm-up. We repeated each test 12 times on a shared
AVX-512 host, pinning one process at a time to CPUs 4, 16, 22 and 25.

| Operation | Baseline µs | Packed µs | Median paired reduction |
| --- | ---: | ---: | ---: |
| Native path, 32 levels | 23.50 | 22.60 | 3.7% |
| Native buffered verification | 61.16 | 59.15 | 3.6% |
| Portable path, 32 levels | 32.88 | 31.65 | 3.6% |
| Portable buffered verification | 103.69 | 101.18 | 1.5% |

Host load varied. The time columns are medians, and the percentages are
medians of the change within each run. All 12 native runs improved for
both operations. Some portable full-verification runs were slower.

In a separate 12-run comparison we rotated `--cached`, `--batch` and
leanVM 0.23.0 on the same cores. For each of the 24 prepared requests,
the C harness called `lpq_xmss_verify` with the four-byte little-endian
index prepended to the signature. It took 47.61 µs per signature.
Lean took 65.30 µs for independent checks in `--cached` and 47.68 µs
with one miss and 23 hits on the same block. With all inputs available,
`--batch` took 41.07 µs per signature in groups of eight. This measures
throughput and excludes time spent collecting a batch. The older
measurements below predate the packed path loop.

#### Direct message packing

The first line of `--weights` compares the previous list-based digest
with direct packing on prepared fields. The benchmark checks the full
32-byte outputs, including separate cases around the 128-byte and
136-byte input boundaries. To reproduce it with PyCryptodome installed,
run the following commands on an available core.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 11 .lake/build/bin/benchVerify --weights /tmp/xmss24.jsonl
taskset -c 11 .lake/build/bin/benchVerify-native --weights /tmp/xmss24.jsonl
```

We used 24 distinct valid signatures at indices 0–23. A separate local
benchmark linked the previous and current buffered verifiers into one
executable to compare individual checks without path caching. Both tests
alternated the order of the two methods, discarded one warm-up and took
the median of 200 samples divided by 24. We repeated each test 12 times
per build, pinning one process at a time to CPUs 4, 16, 22 and 25 on a
shared AVX-512 host.

| Operation | Previous µs | Direct µs | Median paired reduction |
| --- | ---: | ---: | ---: |
| Native digest | 5.12 | 2.46 | 52.7% |
| Native buffered verification | 73.59 | 71.01 | 4.5% |
| Portable digest | 6.68 | 3.36 | 50.0% |
| Portable buffered verification | 143.74 | 139.50 | 3.6% |

The percentage column takes the median of within-run reductions. Host
load varied, so ratios of the two time columns can differ. The measurements
below predate direct message packing.

#### Single checks with a shared upper path

Use the zero-seed fixture below with PyCryptodome installed. The generator
signs the same 36-byte message at indices 0–23. The benchmark checks the
entire file before timing valid rows. It also primes the cache and changes
the randomizer, each WOTS value and each sibling in turn. It checks the
expected root separately on a cache hit.

```sh
python3 scripts/verification_inputs.py --mutations > /tmp/xmss-stream.jsonl
taskset -c 11 .lake/build/bin/benchVerify-native --cached /tmp/xmss-stream.jsonl
taskset -c 11 .lake/build/bin/benchVerify-native --weights /tmp/xmss-stream.jsonl
```

With `--cached`, each sample verifies 24 prepared requests in order.
The buffered method calls `Fast.verifyBuffer`. Cold starts with `none`
for every signature. Stream starts with `none` once per sample and passes
the cache between calls, giving one miss and 23 hits. Each call returns
immediately. The benchmark rotates the three methods and takes the median
of 201 samples after a warm-up. It excludes JSON and buffer preparation.

On a shared AVX-512 host, we ran 12 pairs of native Lean and leanVM 0.23.0
measurements, alternating order and pinning one process at a time to CPUs
4, 16, 22 and 25. The C harness passed the same 24 inputs to
`lpq_xmss_verify` individually with the four-byte little-endian index
already prepended. It used the same warm-up and sample count.

| Method | Median µs per signature |
| --- | ---: |
| Lean buffered | 82.51 |
| Lean cold | 82.11 |
| Lean stream | 60.81 |
| leanVM individual | 51.37 |

Host load varied. Taking the percentage change within each run before
computing the median, the stream saved 26.7% against buffered verification
and cold added 0.8%. The stream took 18.7% longer than leanVM. Unrelated
keys or blocks generally miss, so use the buffered API for isolated checks.

The remaining lines of `--weights` time digest preparation and the weight test, including digit
expansion when required. It compares summing the list to checking the
packed digest first. Flipping the first randomizer bit gave 24 wrong
weights. In a separate set of 20 paired runs per build on the same cores,
the native median time fell by 9.0% for valid digests and 22.9% for wrong
weights. The portable reductions were 8.8% and 23.1%. These percentages
apply only to this phase.

#### Direct address packing

Verification now [packs the public seed and address](Fast/VerifyHeader.lean)
directly into four Keccak lanes for WOTS recovery, compression and path
hashing. The layer and tree fields are zero in XMSS. The domain byte
and the four big-endian bytes of the key-pair index occupy the last
five bytes of the prefix. The [header proof](Proof/Fast/VerifyHeader.lean)
checks both the 32-byte prefix and the 40-byte compression header
against their byte encodings. Unusual seed lengths use the previous
prefix encoder.

We repeated the individual verification experiment on the 24 signatures
described below. Times are medians in µs per signature over three native
rounds or two portable rounds on CPUs 4, 16, 22 and 25 of a shared AVX-512
host. We rotated the two native builds with leanVM 0.23.0 and alternated
the two portable builds. The percentage is the median reduction across
matching signatures, rounds and CPUs.

| Verification | Previous | Direct packing | Paired reduction |
| --- | ---: | ---: | ---: |
| Native list | 85.36 | 80.64 | 5.5% |
| Native buffer | 64.08 | 59.20 | 8.2% |
| Portable list | 111.72 | 106.48 | 4.0% |
| Portable buffer | 92.92 | 88.29 | 5.1% |

Native WOTS recovery went from 25.30 to 23.80 µs, compression from
11.77 to 9.24 µs and the authentication path from 28.62 to 27.81 µs.
Individual leanVM verification took 46.50 µs through its C ABI.

In a separate comparison of `Fast.verifyMany`, we alternated the native
builds for six rounds on each of CPUs 5, 9, 27 and 31. With 24 prepared
inputs per call, the median time per signature went from 48.48 to
41.22 µs, a 14.2% paired reduction. This is throughput for ready batches.
The single-signature measurements above use different CPUs and call sizes.

#### WOTS recovery and digest input

The [verifier](Fast/Driver.lean) appends each part of the digest input
to the remaining suffix. This avoids copying the growing prefix after
each append. Together with the [recovery changes](Fast/Recover.lean),
this reduced native median digest time from 6.04 to 5.41 µs and the
WOTS chain phase from 25.83 to 24.55 µs. Native WOTS compression and
authentication path times changed by less than 1%.

We used the 24 signatures and measurement procedure described below.
The table reports µs per signature. Each percentage is the median change
for matching inputs, rounds and CPUs. Portable results varied by CPU,
with little change overall.

| Individual verification | Previous | Updated | Paired time change |
| --- | ---: | ---: | ---: |
| Native list | 85.03 | 83.02 | −2.7% |
| Native buffer | 64.45 | 62.12 | −3.2% |
| Portable list | 110.69 | 111.04 | +0.7% |
| Portable buffer | 92.52 | 91.76 | −0.8% |

Individual leanVM 0.23.0 verification took 43.46 µs through its C ABI.
In a separate comparison of the two native Lean builds, we alternated
their order over six rounds on each of CPUs 5, 9, 27 and 31. For lists of
24 requests, `Fast.verifyMany` went from 46.87 to 44.92 µs per signature,
a median paired reduction of 3.0%. This measures throughput on ready
batches, excluding any time spent collecting inputs.

#### Packed verification and batch throughput

```sh
taskset -c 11 .lake/build/bin/benchVerify --batch Tests/VerificationCorpus.jsonl
taskset -c 11 .lake/build/bin/benchVerify-native --batch Tests/VerificationCorpus.jsonl
```

The benchmark checks the expected results for every verification row.
It also tests lengths 0–17, a corrupted last sibling and an out-of-range
index in every lane, and a long list with 100,001 early rejections followed
by eight valid signatures. For timing, it uses valid rows and repeats them
to fill eight lanes when the file contains fewer than eight. It alternates
the order of `xs.map Fast.Verification.verify` and `Fast.verifyMany xs` on
the same prepared buffers. After one warm-up it reports the median of 200
calls divided by the input count. This measures throughput once the inputs
are available. It excludes time waiting to fill a batch.

To reproduce the larger input set, install PyCryptodome and build the
native runner and benchmark as above. The generator uses the signing
benchmark's zero-seed pruned fixture and 36-byte message for indices 0–23.
Add `--mutations` to include 2,496 one-bit changes across the WOTS values
and path siblings. Both builds rejected every change.

```sh
python3 scripts/verification_inputs.py > /tmp/xmss24.jsonl
taskset -c 11 .lake/build/bin/benchVerify-native /tmp/xmss24.jsonl --check
taskset -c 11 .lake/build/bin/benchVerify-native --batch /tmp/xmss24.jsonl
```

On a shared AVX-512 host, we pinned one process to each of CPUs 4, 16, 22
and 25. For individual verification, we rotated the previous and new
binaries with leanVM 0.23.0 over three native rounds and alternated the
portable builds over two rounds. Times are medians in µs per signature
across 288 native or 192 portable per-signature measurements. Reductions
are medians paired by CPU, round and signature.

| Individual verification | Previous | Packed | Paired reduction |
| --- | ---: | ---: | ---: |
| Native list | 88.39 | 84.89 | 4.1% |
| Native buffer | 67.68 | 64.21 | 5.3% |
| Portable list | 119.77 | 116.18 | 3.2% |
| Portable buffer | 99.10 | 95.74 | 3.5% |

Native WOTS compression fell from 14.99 to 11.54 µs. The individual
path still took about 28 µs. For context, individual leanVM verification
took 43.83 µs through its C ABI with the index already attached.

The separate `--batch` experiment timed a list of 24 prepared requests
per call. Both columns include traversing that list and returning the
24 results. We ran five rounds on each of the same four CPUs. Each time
is the median across 20 runs in µs per signature. Each reduction compares
the two methods within a run before taking the median.

| Build | Individual calls over list | Groups of eight | Paired reduction |
| --- | ---: | ---: | ---: |
| Native | 76.39 | 50.61 | 34.2% |
| Portable | 111.08 | 107.92 | 3.4% |

#### Borrowed input, SIMD tails and direct buffer reads

The following measurements predate packed verification and batching.

We compared the previous and current builds on 24 signatures at indices
0–23 from the zero-seed pruned key, using the signing benchmark's 36-byte
message. Each measurement used one warm-up and 200 timed verifications.
On a shared AVX-512 host, we rotated both native builds and leanVM 0.23.0
over three rounds on each of CPUs 4, 16, 22 and 25. We alternated the
portable builds over two rounds on the same cores. The table gives medians
in microseconds across 288 native or 192 portable measurements.

| Build | Previous list | Current list | Current buffer | leanVM |
| --- | ---: | ---: | ---: | ---: |
| Native | 103.49 | 87.61 | 67.16 | 43.51 |
| Portable | 124.00 | 114.47 | 95.85 | — |

Pairing by CPU, round and signature, the median reduction for the list API
was 15.4% native and 7.2% portable. Native WOTS recovery fell from 37.57
to 25.37 µs. Using an existing signature buffer saved a further 23.3%
native and 16.2% portable relative to the current list API. The list
measurement runs alongside separate phase clocks, then the benchmark
times the buffer API in its own loop. Lean excludes JSON and process
startup. We called leanVM from Python through its C ABI with the four-byte
index already attached. These comparisons depend on host load and the
calling interfaces.

The reference runner and both Lean builds rejected 2,496 one-bit changes
across those 24 signatures and 216 additional length mutations of the
verification fixtures. The buffer checks covered the same mutations.

#### Earlier verification measurements

Before the scalar Keccak and address changes above, we measured the new
signature reader, path loop and WOTS recovery on a shared AVX-512 host. We rotated the four
binaries over four rounds on each of CPUs 5, 9, 27 and 31. Each process
timed 200 verifications after a warm-up for each valid corpus signature
(indices 7 and 4,294,967,295). Each entry is the median of those 32
per-signature medians, in microseconds. The phase clocks run separately.
Previously the path clock included a second traversal of the signature
prefix. The new chain clock includes returning the suffix to the caller.

| Verifier | Full verification | Digest | WOTS chains | Compression | Path |
| --- | ---: | ---: | ---: | ---: | ---: |
| Previous portable | 154.98 | 5.64 | 77.44 | 14.29 | 45.72 |
| After the earlier changes, portable | 123.61 | 5.73 | 60.74 | 14.46 | 30.27 |
| Previous native | 132.77 | 5.66 | 54.68 | 14.39 | 46.42 |
| After the earlier changes, native | 101.00 | 5.86 | 38.10 | 15.48 | 32.39 |

Pairing by CPU, round and signature, the median reduction in total
verification time was 21.9% portable and 23.2% native. Each run passed
the `--check` budget of seven times the measured cost of 112 scalar
permutations. Shared-machine load can affect these figures.

We also verified 24 signatures at indices 0–23 from the zero-seed
pruned key and the 36-byte message used in the signing benchmark.
Across two rounds on each of the same four CPUs, the median native
time fell from 136.47 to 107.45 µs. The median paired reduction was
20.9%. On those signatures leanVM 0.23.0 took 43.6–44.1 µs across the
four CPUs. We called its C ABI from Python, with the index prefix
already attached, and timed 200 calls per signature after a warm-up.
The Lean timings use the internal benchmark and exclude JSON.

For each of those signatures, flipping one bit in each of the 72 WOTS
values and 32 authentication siblings in separate trials produced
2,496 invalid signatures. The reference, portable and native verifiers
rejected all of them.

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
