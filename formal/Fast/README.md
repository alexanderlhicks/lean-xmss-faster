# The fast implementation: what is proved and what is trusted

`Fast/` holds the code that the `fast` runner executes. Every function the runner calls has a
proved equality to the readable reference at Keccak-f[1600] for every input. The reference is
in [Scheme/Core/Reference.lean](../Scheme/Core/Reference.lean) and is instantiated in
[Scheme/Core/Concrete.lean](../Scheme/Core/Concrete.lean). The reference in turn computes what the
reviewed specification computes. This page lists those equalities and the checks that enforce
them. It also states what the compiled executable trusts beyond them.

## From the audited text to the fast code

1. **The audited text and `Spec`.** [Audit/Pin3b90ffe/](../Audit/Pin3b90ffe) is the specification at
   the audit pin, verbatim. `scripts/check_audit_copy.py` checks it against the pin's Git blobs. [Audit/Migration.lean](../Audit/Migration.lean) proves `keygen_eq`, `sign_eq`,
   `verify_eq` and `randomizer_eq` between it and this tree's `Spec`.
2. **`Spec` and the readable reference.** `Spec` computes with Keccak-f[1600] as an oracle. Run
   against the permutation itself, it returns what the readable `Spec.Gen` functions return with
   the concrete sponges. The `ref` runner executes these as `Spec.Ref.keygen Keccak.keccakF1600`,
   `Spec.Ref.sign Keccak.keccakF1600` and so on.
3. **The readable reference and `Fast/`.** The table below lists each equality, proved in
   [Proof/Fast/](../Proof/Fast). [Statements/Implementation.lean](../Statements/Implementation.lean)
   composes it with step 2 to give the `*_reviewed` theorem. [StatementsCheck.lean](../StatementsCheck.lean)
   pins those statements.
4. **The shared Keccak.** The packed permutation, sponges, four- and eight-way batching and the
   20-byte chain kernels come from
   `HashSigTools`. See [vendor/hashsig-tools/HashSigTools/Fast/README.md](../vendor/hashsig-tools/HashSigTools/Fast/README.md).

| Runner operation | Fast function | Reference at Keccak-f[1600] | Equality | Against the reviewed spec |
| --- | --- | --- | --- | --- |
| `keccak`, `shake` | `Fast.keccak`, `Fast.shake` | `Ref.keccak`, `Ref.shake` | `Fast.keccak_eq`, `Fast.shake_eq` | `keccak_eq_reviewed`, `shake_eq_reviewed` |
| `keygen` | `Fast.keygen S b`: the tree of height `b` over the one-time keys below `2^b`, then the spine of surrogates up to the root (`Gen.spine`). A complete 1,024-leaf tree is built by `Fast.BlockTree.full`, which hashes pairs of eight-leaf batches straight into eight parents and keeps every row (shared `FastKeccak.Tree8.build`); other trees use array-backed Merkle levels hashed four at a time (`merkleNodes`). Each one-time key reads its 80 secrets from SHAKE256 four chains per ten lanes and advances them through the shared 20-byte chain kernel (`Chain8.endpoints`), then hashes the serialized endpoints (`Fast.compress`). Leaves are generated eight at a time, one per vector lane, from SHAKE through the chains to the compression, without serializing the endpoints (`LeafBatch.generate`, `run8With`, the generated `Leaf8Layout`); seeds of 94 bytes or more and other public seed lengths take `wotsPkNode` leaf by leaf (`generate_eq`) | `Ref.keygen` | `Fast.keygen_eq` | `keygen_eq_reviewed` |
| `sign` | `Fast.sign`, which for a full lower block keeps only the selected sibling of each level (`Fast.BlockTree.opening`, the same `Tree8.build` without retained rows) and otherwise keeps the block's levels packed, encoding only the selected siblings (`path_full`, `path_eq`). The opened chains run four or eight at a time from the SHAKE lanes, each to its own digit (`SignChains.run`) | `Ref.sign` | `Fast.sign_eq` | `sign_eq_reviewed` |
| `signBounded` | `Fast.signTriesWith` | `Ref.signTriesWith` | `Fast.signTriesWith_eq` | `signTriesWith_eq_reviewed` |
| `sign` and `signBounded` under `fast --cache-block` | `Fast.signCached`, given any retained block | `Ref.signTriesWith` | `Fast.signCached_eq` | `signCached_eq_reviewed` |
| `keygen` under `fast --parallel` | `Fast.keygenUsing true`: a complete tree of height ten or more is split into 32 subtrees, each built by its own `Task.spawn` (`Fast.BlockTree.schedule`), whose levels are joined in address order before the caller hashes the top five levels (`Fast.BlockTree.parallel`, `parallel_eq`, `levelsWith_eq`); other shapes and seed lengths use the serial builder | `Ref.keygen` | `Fast.keygenUsing_eq` | `keygenUsing_eq_reviewed` |
| `sign` and `signBounded` under `fast --parallel`, with or without `--cache-block` | `Fast.signCachedUsing true`, which builds a new signing block with the parallel builder and searches for the randomizer in parallel (`Fast.randomizerTriesUsing`, below); on a cache miss with the full attempt budget, standard key lengths and a 1,024-leaf block it runs the search on the calling thread while the subtree tasks build the block, keeping the block only if the search succeeds (`SigningBlock.prepare`, `BlockTree.parallelWith`, `SigningBlock.prepare_eq`); without `--cache-block` the runner passes no retained block and keeps none | `Ref.signTriesWith` | `Fast.signCachedUsing_eq` | `signCachedUsing_eq_reviewed`; for `sign` in every mode, against `Spec.sign`, `runner_sign_eq_reviewed` |
| `randomizerTries` | `Fast.randomizerTries`, with the 124-byte input packed once per run of low 16-bit counters, a digit-weight table over the 20 digest bytes and eight candidates per `Eight.permute8` batch (`weightTest_eq`, `search8_eq`, `randomizerTries_gen`) | `Ref.randomizerTries` | `Fast.randomizerTries_eq` | `randomizerTries_eq_reviewed` |
| `randomizerTries` under `fast --parallel` | `Fast.randomizerTriesUsing true`: for a budget above 2,048 trials, windows of 32 adjacent 2,048-trial ranges, each searched by its own `Task.spawn`, joined in counter order so the earliest hit and its logical attempt count win; the caller searches a window's partial range, and a hit stops before the next window (`ParallelSearch.loop`, `window`, `merge`) | `Fast.randomizerTries`, including across the 160-bit counter wraparound | `ParallelSearch.randomizerTriesUsing_eq` | `randomizerTriesUsing_eq_reviewed` |
| `verify` on a byte list | `Fast.verify`, which reads the leaf index from the signature, hashes the 124-byte digest input in one block (`messageDigest`), tests the digit weight from the digest lanes before decoding the digits (`checkWeight`, `laneWeight_eq`, `digestDigits_eq`), recovers the WOTS endpoints eight or four chains at a time, each from its own digit with its own chain address (`recoverNodes`, `Recover.run`, `recover_eq`), compresses the 80 endpoints directly into 13 blocks (`VerifyCompression.leaf_eq`, `compress_eq`) and climbs the authentication path with the parent header packed once (`climbNodes`, `climbNodes_eq`) | `Ref.verify` | `Fast.verify_eq` | `verify_eq_reviewed` |
| `verify` on a `ByteArray` (fast JSON runner) | `Fast.verifyBuffer`, with direct reads of the 80 WOTS values and 32 siblings (`Signature.bufferBody_eq`) | `Ref.verify` on `sig.data.toList` | `Fast.verifyBuffer_eq` | `verifyBuffer_eq_reviewed` |
| `verifyMany` | `Fast.verifyMany`, with eight independent authentication paths per full group on eight-lane builds (`Batch.climb_eq`, `Batch.groups_eq`) | `verifyBuffer` on each element, in order | `Fast.verifyMany_eq` | `verifyMany_eq_reviewed` |

The 42-byte header leaves two bytes after its five complete lanes. Each pair of 20-byte
nodes contributes five more lanes and a two-byte carry. [VerifyCompression](VerifyCompression.lean)
places the resulting 205 words into twelve full rate blocks, then passes the remaining
word and two bytes to `Compression.finishTail`. The [equality](../Proof/Fast/VerifyCompression.lean)
checks that schedule against `Compression.digest`, including the general fallback.

[Batch verification](BatchVerify.lean) reuses the individual length, weight and WOTS checks.
Each lane keeps its own index, sibling list, header and expected root. If any lane fails
before the climb, the others finish independently. There is no path cache.

## Eight leaves per vector

[LeafBatch.lean](LeafBatch.lean) generates WOTS leaves eight at a time, one leaf per lane of the
interleaved state (`Eight.Wide`, whose row `r` holds word `r` of all eight states). Nothing is
transposed between stages:

1. the eight SHAKE inputs differ only in the leaf index (`withLeaf`), absorb in one block, and
   squeeze twelve blocks, each one eight-way permutation;
2. each of the 80 chains reads its 20-byte start from those rows and runs its three steps for all
   eight leaves at once (`Chain8.runNodes`, with the chain index ORed into one row of a leaf
   template interleaved once per batch, `withHeight8`);
3. each endpoint goes straight into the rows of the 13 compression blocks behind the 42-byte header,
   two bytes past a lane boundary, and the eight compressions absorb together.

The straight-line schedule, [Leaf8Layout.lean](Leaf8Layout.lean), is generated by
`python3 -m hashsig_tools.leaf8_layout --chains 80 --namespace leanXMSS.Fast.LeafBatch Fast/Leaf8Layout.lean`
(run in `formal/` with `PYTHONPATH=vendor/hashsig-tools/python`). Its `leaf8Gen` takes the eight-way
permutation and the chain step as arguments. [Proof/Fast/LeafBatch.lean](../Proof/Fast/LeafBatch.lean)
instantiates them with the scalar permutation in each lane (`Eight.lift permute`) and arbitrary
chains, and checks by unfolding that every lane computes the one-leaf list schedule `leafWords`
(`leaf8Gen_lanes`). The equation is added with `kernel_rfl_theorem`
([shared](../vendor/hashsig-tools/HashSigTools/Proof/KernelRfl.lean)), which has Lean's kernel check
`rfl` directly: the elaborator would substitute each of the schedule's 3,500 `let`s into the rest of
the body. `Eight.permuteWide_eq` and `Chain8.runNodes_lanes` then replace the arguments by the real
kernels, and `run8With_eq` gives `wotsPkNode` at each index. Public seeds of other lengths and SHAKE
inputs of 136 bytes or more take the leaf-by-leaf path.

`benchVerify-native --kernels` times the two costs under a leaf: an eight-way permutation, and one
chain of each of eight leaves.

Each equality holds for every argument. That includes keys, messages and signatures of the
wrong length, every pruning `b` and leaf index, and every search limit and start. No theorem assumes a well-formed input. The proofs use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`; [AxiomsCheck.lean](../AxiomsCheck.lean) checks
every declaration under `Fast`, `Proof` and `HashSigTools`.

## Running the reference at fast speed

[Csimp.lean](Csimp.lean) turns these equalities into `@[csimp]` theorems. In code compiled after
`import Fast.Csimp`:

- `Spec.Ref.F1600.keygen`, `sign`, `signTriesWith`, `randomizerTries`, `verify`,
  `keccak` and `shake`, which are the reference at Keccak-f[1600], become the fast functions in
  the table;
- `Keccak.keccakF1600` and the shared readable sponges become the packed ones. Code that passes
  `Keccak.keccakF1600` to a `Spec.Ref` function keeps the reference's structure and runs the
  packed permutation.

A program written against the reference therefore gets the fast code with the same results.
Code compiled before the import, including the `ref` runner, is unchanged.

Three test modules check the compiled IR. `HashSigTools.Runner.CompiledCalls` follows every call
from a definition.

- [Tests/Csimp.lean](../Tests/Csimp.lean): each probe that names the reference reaches the fast
  function and never the readable `Keccak.round`. Each `@[csimp]` theorem is also restated
  against the reference expression it replaces.
- [Tests/ReferenceRunnerCalls.lean](../Tests/ReferenceRunnerCalls.lean): the `ref` runner's
  `main` reaches `Keccak.round` and avoids both `Hex.decode` and `Fast.verifyBuffer`.
  Its import graph contains no packed permutation.
- [Tests/FastRunnerCalls.lean](../Tests/FastRunnerCalls.lean): the `fast` runner's `main`
  reaches `Hex.decode`, `Fast.verifyBuffer`, `Fast.verifyMany`, `FastKeccak.permute` and the four-way `wideRounds`.
  It never reaches the list verifier `Fast.verify` or `Keccak.round`.

The differential campaigns therefore compare two separately compiled programs.

## What the fast executable trusts

The equalities are about Lean definitions. The executable runs their compiled code, so it also
trusts the following:

- Lean's compiler, from definitions through IR to C.
- Lean's runtime and the toolchain's built-in `@[extern]` implementations of `UInt8`, `UInt64`,
  `Nat`, `List`, `Array` and `ByteArray` operations in `Init`. Under `--parallel` this includes
  the task scheduler behind `Task.spawn` and `Task.get`: the proofs use their logical meaning
  (`(Task.spawn f).get = f ()`), and the runtime must run each task to that result.
- The C compiler and linker shipped with Lean, and the C library.
- The line protocol in [Runner/Protocol.lean](../Runner/Protocol.lean) and
  `HashSigTools.Runner.Protocol`, which parses hex JSON requests, carries the signing cache
  between requests, and prints results. [Tests/Hex.lean](../Tests/Hex.lean) proves that the
  fast signature decoder agrees with the shared decoder on every string and that the two
  `verifyRequest` handlers, and the two `verifyManyRequest` handlers, return identical verdicts or
  errors for every parsed request. `StatementsCheck.lean` pins both.
  JSON parsing, operation dispatch, cache handling and output remain outside this proof.

| Check | Where it runs | It fails when |
| --- | --- | --- |
| `scripts/CheckFastImports.lean`, `scripts/CheckReferenceImports.lean` | `Formal` | a runner imports a module outside `Scheme.Core`, `Fast`, `HashSigTools.Fast` and the protocol (the reference may import neither `Fast` nor `HashSigTools.Fast`). They also fail when a runner links an `@[extern]` or `@[implemented_by]` override outside the toolchain, or the reference links an `@[csimp]` theorem |
| `Tests/*RunnerCalls.lean`, `Tests/Csimp.lean` | `Formal` (`lake build`) | a runner's compiled code reaches the other runner's permutation, or a substitution does not take effect |
| `python3 -m hashsig_tools.linkcheck ref fast fast-native` | `Formal` | an executable contains a symbol defined by an archive outside the Lean toolchain. Lake links every dependency's `extern_lib` |
| `scripts/check_verify_protocol.py` | `Formal` | a fast runner disagrees with `ref` on a verification verdict or input error, including mixed-case hex and Unicode |
| `scripts/check_runners.py`, `scripts/check_signing_cache.py` | `Formal` | `ref` and `fast` disagree with a fixture that `evm/xmss.py` computed (`scripts/make_fixtures.py`), or a cached, parallel, or parallel and cached session differs from stateless signing, or parallel key generation differs from serial at `b` = 3, 9, 10 and 11, or the parallel randomizer search differs from `Tests/SigningSearches.jsonl` or from the serial search at task and window boundaries and across the counter wraparound. `Tests/RetainedLevels.jsonl` has `ref`, `fast` and `fast-native` reproduce a key at `b = 11`, whose level 10 holds two kept nodes |
| `benchVerify` and `benchVerify-native` on `Tests/VerificationCorpus.jsonl` | `Formal` | a list or buffer check fails, ordered batches disagree with the fixtures or per-lane mutations, or compression differs at the layout boundaries. Timing is informational |
| `benchVerify --parents`, `benchVerify-native --parents` | `Formal` | the four-way Merkle levels of a 1,024-leaf block differ from a scalar control at any of 101 block offsets |
| `benchVerify --block`, `benchVerify-native --block` | `Formal` | the WOTS leaf source differs from leaf-by-leaf `wotsPkNode` for seeds of 32 bytes and of 93, 94 and 95 bytes (a SHAKE input of 135, 136 and 137 bytes), or `BlockTree.full` or `BlockTree.opening` differs from the general block builder at 17 block offsets and selected leaves |
| `benchVerify --leaves`, `benchVerify-native --leaves` | `Formal` | eight-leaf WOTS generation or the per-block source (`generateTree`) differs from leaf-by-leaf `wotsPkNode`, on tails of 0–16 leaves, seeds around the rate boundary, a short public seed and leaf indices across byte boundaries |
| `scripts/fuzz_sign.py`, `scripts/fuzz_verify.py` | `Formal differential campaign` | fast Lean, the reference runner, `evm/xmss.py` or leanVM 0.25.0 disagree. The assembled EVM verifier is compared only under `fuzz_verify.py --solidity`, which the scheduled campaign does not pass; run it locally as in the README |

### The CPU-specific build

`python3 -m hashsig_tools.native` builds `fast-native`. It recompiles the C that Lean generated
for the four-way and eight-way Keccak kernels with `-march=native` and LLVM's SLP vectorizer forced
on, and the scalar permutation (`HashSigTools.Fast.Keccak`) with `-march=native` alone, so it can use
native rotate and AND-NOT instructions. On AVX-512 hosts the scalar module also gets
`-mprefer-vector-width=256`, to avoid 512-bit stores when `permuteThree` clears its unused lanes. The eight-way module is compiled there with a shallower SLP search and LLVM's `-greedy-reverse-local-assignment`, which keep its 232 fixed rotations at full vector width and cut its vector stack accesses from 239 to 141; the definitions and proofs are unchanged. Key generation, the randomizer search and verification use these kernels. On a host with AVX-512 it also re-elaborates `HashSigTools.Fast.Chain8` with
`hashsig.eightChains=true`, so WOTS chains are advanced eight at a time instead of four. That is the
one Lean definition in which `fast-native` can differ from `fast`. The proofs are checked with the
switch `false`. They cover both values because the switch is `opaque`. Its readers are `Chain8.batch8`,
the shared `Tree8.hash`, `Fast.recoverNodes`, `Fast.hashEight`, `Fast.verifyMany` and `Fast.SignChains.run`, and their
equalities are proved by cases on it. Only `Chain8` is re-elaborated; the other modules read the value
from the C global that `Chain8`'s object defines. The script prints which schedule it chose, and the
[shared README](../vendor/hashsig-tools/HashSigTools/Fast/README.md#the-cpu-specific-build) gives
the details. The vector instructions are LLVM's. CI replays the corpora and the cache session through it.
`scripts/fuzz_sign.py --fast-runner fast-native` and `scripts/fuzz_verify.py --fast-runner
fast-native` compare its keys, signatures and verdicts with the reference runner, Python and
leanVM, and the nightly campaign runs both. The result holds only for the CPU that built it, so
rebuild and replay on each machine.

## What is not covered

- Timing and other side channels. Nothing here is designed or checked to run in constant time.
- Erasing secrets from memory. Under `--cache-block` the runner keeps the secret seed, public
  parameter and lower tree until a successful signature replaces the block or the session ends.
  The runtime does not clear freed memory.
- Leaf-index reuse. The runners do not record which indices have signed. The caller must use
  each index once.
- Resource use beyond what the corpus replays observe.
