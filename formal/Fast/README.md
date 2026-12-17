# The fast implementation: what is proved and what is trusted

`Fast/` holds the code that the `fast` runner executes. Every function the runner calls has a
proved equality to the readable reference at Keccak-f[1600] for every input. The reference is
in [Scheme/Core/Reference.lean](../Scheme/Core/Reference.lean) and is instantiated in
[Scheme/Core/Concrete.lean](../Scheme/Core/Concrete.lean). The reference in turn computes what the
reviewed specification computes. This page lists those equalities and the checks that enforce
them. It also states what the compiled executable trusts beyond them.

## From the audited text to the fast code

1. **The audited text and `Spec`.** [Audit/Pin8bb05c9/](../Audit/Pin8bb05c9) is the audited
   specification, verbatim. `scripts/check_audit_copy.py` checks it against the audit commit's
   Git blobs. [Audit/Migration.lean](../Audit/Migration.lean) proves `keygen_eq`, `sign_eq`,
   `verify_eq` and `randomizer_eq` between it and this tree's `Spec`.
2. **`Spec` and the readable reference.** `Spec` computes with Keccak-f[1600] as an oracle. Run
   against the permutation itself, it returns what the readable `Spec.Gen` functions return with
   the concrete sponges. The `ref` runner executes these as `Spec.Ref.keygen Keccak.keccakF1600`,
   `Spec.Ref.sign Keccak.keccakF1600` and so on.
3. **The readable reference and `Fast/`.** The table below lists each equality, proved in
   [Proof/Fast/](../Proof/Fast). [Statements/Implementation.lean](../Statements/Implementation.lean)
   composes it with step 2 to give the `*_reviewed` theorem. [StatementsCheck.lean](../StatementsCheck.lean)
   pins those statements.
4. **The shared Keccak.** The packed permutation, sponges and four-way batching come from
   `HashSigTools`. See [vendor/hashsig-tools/HashSigTools/Fast/README.md](../vendor/hashsig-tools/HashSigTools/Fast/README.md).

| Runner operation | Fast function | Reference at Keccak-f[1600] | Equality | Against the reviewed spec |
| --- | --- | --- | --- | --- |
| `keccak`, `shake` | `Fast.keccak`, `Fast.shake` | `Ref.keccak`, `Ref.shake` | `Fast.keccak_eq`, `Fast.shake_eq` | `keccak_eq_reviewed`, `shake_eq_reviewed` |
| `keygen` | `Fast.keygen`. Each full 1,024-leaf block is built by `Fast.BlockTree.full`: pairs of eight-leaf batches are hashed straight into eight parents and every row is kept (shared `FastKeccak.Tree8.build`), with the WOTS PRF input, chain template and compression header packed once per block and only the key-pair index updated (`LeafBatch.treeSource`, `generateTree`, `Leaf8.Templates`, `withLeaf`); the last eight nodes and other trees use array-backed Merkle levels hashed four at a time. WOTS leaves generated eight at a time (`Fast.LeafBatch.generate`, falling back to four and then one for the tail): eight-way SHAKE256 and compression across leaves through the shared `FastKeccak.Leaf8` stages, which pass packed blocks directly, chains within each leaf advanced eight or four at a time: on the packed-template path by `Fast.Chains3.endpoints`, which unrolls the three steps of each XMSS chain and, on the eight-way schedule, fuses each step boundary (last eight rounds, digest, rebuilt block, first eight rounds of the next step) into one call, sharing verification's eight-lane loop (`Chains3.runEight`, with consecutive chain indices and starting digit 0) so the chain addresses are packed once per chain (`Chains3.eight_eq`, `Chains3.endpoints_eq`, `leafBlocks3_eq`), and otherwise by `FastKeccak.Chain8.endpointWords`, with endpoints fed straight into the compressor's lanes | `Ref.keygen` | `Fast.keygen_eq` | `keygen_eq_reviewed` |
| `keygenReduced` | `Fast.keygenWith` | `Ref.keygenWith` | `Fast.keygenWith_eq` | `Implementation.keygenWith_eq` |
| `sign` | `Fast.sign`, which for a full lower block keeps only the selected sibling of each level (`Fast.BlockTree.opening`, the same `Tree8.build` without retained rows) and otherwise keeps the block's levels packed, encoding only the selected siblings | `Ref.sign` | `Fast.sign_eq` | `sign_eq_reviewed` |
| `signBounded` | `Fast.signTriesWith` | `Ref.signTriesWith` | `Fast.signTriesWith_eq` | `signTriesWith_eq_reviewed` |
| `sign` and `signBounded` under `fast --cache-block` | `Fast.signCached`, given any retained block | `Ref.signTriesWith` at the scheme's cache depth, height and leaf bound | `Fast.signCached_eq` | `signCached_eq_reviewed` |
| `keygen` and `keygenReduced` under `fast --parallel` | `Fast.keygenUsing true`: a complete tree of height ten or more is split into 32 subtrees, each built by its own `Task.spawn` (`Fast.BlockTree.schedule`), whose levels are joined in address order before the caller hashes the top five levels (`Fast.BlockTree.parallel`, `parallel_eq`, `levelsWith_eq`); other shapes and seed lengths use the serial builder | `Ref.keygenWith` | `Fast.keygenUsing_eq` | `keygenUsing_eq_reviewed` |
| `sign` and `signBounded` under `fast --parallel`, with or without `--cache-block` | `Fast.signCachedUsing true`, which builds a new signing block with the parallel builder and searches for the randomizer in parallel (`Fast.randomizerTriesUsing`, below); on a cache miss with the full attempt budget and standard key lengths it runs the search on the calling thread while the subtree tasks build the block, keeping the block only if the search succeeds (`SigningBlock.prepare`, `BlockTree.parallelWith`, `SigningBlock.prepare_eq`); without `--cache-block` the runner passes no retained block and keeps none | `Ref.signTriesWith` at the scheme's cache depth, height and leaf bound | `Fast.signCachedUsing_eq` | `signCachedUsing_eq_reviewed` |
| `randomizerTries` | `Fast.randomizerTries`, with the input packed once, a digit-weight table and eight candidates per `Eight.permute8` batch | `Ref.randomizerTries` | `Fast.randomizerTries_eq` | `randomizerTries_eq_reviewed` |
| `randomizerTries` under `fast --parallel` | `Fast.randomizerTriesUsing true`: for a budget above 2,048 trials, windows of 32 adjacent 2,048-trial ranges, each searched by its own `Task.spawn`, joined in counter order so the earliest hit and its logical attempt count win; the caller searches a window's partial range, and a hit stops before the next window (`ParallelSearch.loop`, `window`, `merge`) | `Fast.randomizerTries`, including across the 144-bit counter wraparound | `ParallelSearch.randomizerTriesUsing_eq` | `randomizerTriesUsing_eq_reviewed` |
| `verify` | `Fast.verify`, which hashes the message by packing the 122-byte input straight into Keccak lanes, falling back to the general hash for nonstandard field lengths (`Fast.messageDigest`, `messageDigest_eq`); on the buffered path the 18-byte randomizer is loaded into the lanes straight from the signature buffer (`Fast.messageDigestBuffer`, `messageDigestBuffer_eq`) and the public root, decoded once, is written into them from its packed form (`Fast.verifyPacked`, `messageDigestRoot_eq`, `finishRootBlock_eq`), tests the digest's digit weight from its lanes before decoding the digits (`Fast.checkedDigest`, `laneWeight_eq`), on the buffered path reads each WOTS digit straight from the digest lanes instead of building a digit list (`Fast.digestDigit`, `digestDigit_eq`, `VerifyCompression.recoveredDigest_eq`; unusual seed lengths and truncated buffers keep the list), packs the recovered WOTS endpoints straight from their digit groups into the nine compression blocks, without building the ordered endpoint list (`Fast.VerifyCompression.recovered`, `recovered_eq`), compresses them in packed lanes (`Fast.VerifyCompression`), packs the public seed and address straight into Keccak lanes (`Fast.verifyHeader`, `verifyHeader_eq`), on the buffered, batch and cached paths decoding the public seed once, writing it into the message-digest lanes and, only after the weight check, reusing it for the chain, WOTS public-key and tree headers, including the upper path on a cache miss (`Fast.readPrefix`, `Fast.readPackedSeed`, `readPackedSeed_eq`, `Fast.messageDigestSeed`, `messageDigestSeed_eq`, `Fast.verifyHeaders`, `verifyHeaders_eq`, `verifyBuffer_headers_eq`, `verifyCached_headers_eq`), checks the input lengths without traversing oversized suffixes (`Fast.hasBytes`), reads the signature in one pass, checking the whole WOTS range once and then reading two values per step without per-node bounds checks (`Signature.readWots`, `readWots_eq`; a short buffer falls back to the general reader), sorting each WOTS value into its digit group as it is read (`Fast.endpointsAndPath`, `Fast.Recover.readEndpoints`, `readEndpoints_eq`), advances each group eight or four at a time (on the eight-way schedule with the step boundaries fused per starting digit, keeping each lane's own chain address: `Fast.Chains3.recover`, `Chains3.runEight_eq`), filling a partial batch by repeating its last chain, and merges the groups back into signature order (`Fast.Recover.merge`), climbs the authentication path straight from the signature bytes, checking the whole path's range once and then reading siblings without per-node bounds checks or allocations (`Fast.climbBuffer`, `climbFull`, `climbBuffer_eq`; a short buffer falls back to the general reader), feeding each permutation's output lanes into the next parent block without unpacking a node, with a final round that computes only the three output lanes a node needs (`Fast.climbPath`, `FastKeccak.permuteThree`, `climbPath_eq`), and compares the computed root with the public key's root lane by lane after checking its length (`Fast.matchesRoot`, `matchesRoot_eq`; the buffered, batch and cached verifiers compare against the already-decoded root, `sameNode`, `checkPackedRoot_eq`, `CachedVerify.checkPacked_eq`, `verifyBuffer_split_eq`) | `Ref.verify` | `Fast.verify_eq` | `verify_eq_reviewed` |
| `verify` on a `ByteArray` | `Fast.verifyBuffer`, the same verifier reading nodes straight from the caller's array (`Fast.Signature.node`, bounds-checked `uget`) | `Fast.verify` on `sig.data.toList` | `Fast.verifyBuffer_eq` | `verifyBuffer_eq_reviewed` |
| `verify` with a path cache | `Fast.verifyCached x cache`: an opt-in cache of the last accepted upper authentication path. A later signature whose upper path (public seed, subtree index, node after the lower ten levels and every remaining signature byte) is identical reuses the 22 upper parent hashes. Each cache entry carries a proof that its root is that path's root (`VerifiedPath.valid`), and a rejection returns the previous cache (`verifyCached_reject`) | `verifyBuffer` on the same input, for any cache | `Fast.verifyCached_eq` | `verifyCached_eq_reviewed` |
| batches of `verify` | `Fast.verifyMany`: groups of eight independent signatures share the packed WOTS compression (`VerifyCompression.digest8`) and climb their authentication paths together through `Tree8.hash`; a group with an early rejection, and a tail of fewer than eight, are checked one at a time | `verifyBuffer` on each element, in order | `Fast.verifyMany_eq` | `verifyMany_eq_reviewed` |

Each equality holds for every argument. That includes keys, messages and signatures of the
wrong length, indices at or beyond 2^32, every tree height and cache depth, and every search
limit and start. No theorem assumes a well-formed input. The proofs use no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`; [AxiomsCheck.lean](../AxiomsCheck.lean) checks
every declaration under `Fast`, `Proof` and `HashSigTools`.

## Running the reference at fast speed

[Csimp.lean](Csimp.lean) turns these equalities into `@[csimp]` theorems. In code compiled after
`import Fast.Csimp`:

- `Spec.Ref.F1600.keygen`, `keygenWith`, `sign`, `signTriesWith`, `randomizerTries`, `verify`,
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
  `main` reaches `Keccak.round`. Its import graph contains no packed permutation.
- [Tests/FastRunnerCalls.lean](../Tests/FastRunnerCalls.lean): the `fast` runner's `main`
  reaches `FastKeccak.permute` and the four-way `wideRounds`, and never `Keccak.round`.

The differential campaigns therefore compare two separately compiled programs.

## Experiments kept out of the verifier

[MixedRecover.lean](MixedRecover.lean) finishes leftover three-step WOTS chains in spare lanes of a
shorter group's batch. It is proved equal to the default schedule (`MixedRecover.mixed_eq`,
`MixedRecover.verify_eq`) but measured within 1% of it in either direction, so `Fast.verify` does
not use it. Only `benchVerify --mixed` links it. The measurements are in the
[formal README](../README.md#mixed-length-wots-batches). Keep it compiling and checked in CI so the
result stays reproducible, or delete the module, its proof and the `--mixed` mode together.

[`scripts/bench_alignment.py`](../scripts/bench_alignment.py) relinks the benchmark with the scalar
and eight-way Keccak round functions moved to different 64-byte offsets and times each layout with
`benchVerify --alignment FIXTURE`. Moving them changed the kernels' timings but not verification's
reliably, and `-falign-functions=64` made native verification slower, so the build flags are
unchanged. The measurements are in the [formal README](../README.md#keccak-function-alignment).
`--alignment` is not in CI: it needs a fixture with a positive multiple of eight valid signatures
(`scripts/verification_inputs.py` writes 24; `Tests/VerificationCorpus.jsonl` has 29). Nothing
the verifier runs depends on it.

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
  between requests, and prints results. It has no proof. The corpora, the cache session test
  and the campaigns exercise it.

| Check | Where it runs | It fails when |
| --- | --- | --- |
| `scripts/CheckFastImports.lean`, `scripts/CheckReferenceImports.lean` | `Formal` | a runner imports a module outside `Scheme.Core`, `Fast`, `HashSigTools.Fast` and the protocol (the reference may import neither `Fast` nor `HashSigTools.Fast`). They also fail when a runner links an `@[extern]` or `@[implemented_by]` override outside the toolchain, or the reference links an `@[csimp]` theorem |
| `Tests/*RunnerCalls.lean`, `Tests/Csimp.lean` | `Formal` (`lake build`) | a runner's compiled code reaches the other runner's permutation, or a substitution does not take effect |
| `python3 -m hashsig_tools.linkcheck ref fast fast-native` | `Formal` | an executable contains a symbol defined by an archive outside the Lean toolchain. Lake links every dependency's `extern_lib` |
| `scripts/check_runners.py`, `scripts/check_signing_cache.py` | `Formal` | `ref` and `fast` disagree on a corpus request, or a cached, parallel, or parallel and cached session differs from stateless signing, or parallel key generation differs from serial at heights 9–11, or the parallel randomizer search differs from `Tests/SigningSearches.jsonl` or from the serial search at task and window boundaries and across the counter wraparound. `Tests/RetainedLevels.jsonl` has `fast` and `fast-native` reproduce a height-11 key's retained upper levels, computed by `evm/xmss.py` |
| `benchVerify --parents`, `benchVerify-native --parents` | `Formal` | the four-way Merkle levels of a 1,024-leaf block differ from a scalar control at any of 101 block offsets |
| `benchVerify --mixed`, `benchVerify-native --mixed` | `Formal` | the experimental mixed-length WOTS schedule (`MixedRecover.recovered`, not used by the verifier) gives different compression blocks or path offset from the default schedule for any of the 512 combinations of group sizes modulo eight |
| `benchVerify --fused CORPUS`, `benchVerify-native --fused CORPUS` | `Formal` | fused WOTS preparation (`recovered`) gives different compression blocks (every lane of all ten) or a different path offset from recovering the ordered endpoints and then preparing them, or the current verifier rejects a valid corpus signature or disagrees with the previous one |
| `benchVerify --recovery CORPUS`, `benchVerify-native --recovery CORPUS` | `Formal` | reading WOTS values straight into digit groups (`readEndpoints`) gives different endpoints or a different path offset from reading them first and grouping them afterwards, on the corpus's valid signatures |
| `benchVerify --recovery`, `benchVerify-native --recovery` | `Formal` | `readWots` groups values differently from `Recover.read` at offsets on both sides of the buffer end and beyond `USize.size`, for empty, short and full digit lists; `climbBuffer` differs from `climbLoop` for 0–3 siblings at offsets on both sides of the buffer end and beyond `USize.size`; the fused eight-way recovery (`Recover.eight`, run on both builds) differs from `Chain8.run` for starting digits 0–4 on eight chains with addresses across byte boundaries and a repeated index; `endpointsAndPath` differs from `Fast.endpoints` and the path suffix for 0–16 unfinished chains of each digit, digit patterns at eight leaf indices, or short digit lists; `popNode` differs from `readChainValue` on inputs of 0–18 bytes; or `climb` differs from the indexed fold at 4 + H leaf indices; `hasBytes` misjudges a length near 0, 8, 2N, MSG_LEN or SIG; `Signature.node` differs from the list reader at any offset; `matchesRoot` rejects a matching root, accepts a root with any one byte flipped, or misjudges a root of length 0 to N + 1; fused preparation (`recovered`) differs from `prepare` for a standard or a one-byte-short public seed; or `permuteThree` differs from the first three lanes of `permute` along a chain of 256 permutations |
| `benchVerify --weights CORPUS`, `benchVerify-native --weights CORPUS` | `Formal` | direct message packing (`messageDigest`) disagrees with hashing the concatenated input, on boundary cases (index bytes, field lengths on both sides of the layout guard) or on the corpus; or the early lane-weight check (`checkedDigits`) disagrees with decoding the digits and summing them, on the corpus's valid signatures or on copies whose randomizer is changed so the weight is wrong |
| `benchVerify --root CORPUS`, `benchVerify-native --root CORPUS` | `Formal` | the packed-root verifier and the split-key verifier disagree with each other or with the corpus on any row, or their digests differ when any of the 36 public-key bytes is flipped |
| `benchVerify --digest-seed CORPUS`, `benchVerify-native --digest-seed CORPUS` | `Formal` | the shared-seed verifier and a verifier that rereads the seed for the digest disagree with each other or with the corpus on any row; the seed-based digest differs from `messageDigestRoot` on the valid rows, with any one of the 36 public-key bytes flipped, or with any one of the first N signature bytes flipped; or either verifier accepts a signature whose digest has the wrong weight |
| `benchVerify --seed CORPUS`, `benchVerify-native --seed CORPUS` | `Formal` | the shared-seed verifier and the verifier that packs each header separately disagree with each other or with the corpus on any row, or the shared and separate chain, WOTS public-key and tree headers differ on the corpus keys or on seeds with any one byte set to 0xff, at four key-pair indices up to 2^H − 1 |
| `benchVerify --randomizer CORPUS`, `benchVerify-native --randomizer CORPUS` | `Formal` | a verifier that copies the randomizer into a list, or the current verifier, disagrees with the corpus's expected result on any row, or the in-place and copied message digests differ on the valid signatures |
| `benchVerify --digits CORPUS`, `benchVerify-native --digits CORPUS` | `Formal` | WOTS preparation from digits read straight out of the digest (`recoveredDigest`) gives different compression blocks or path offset from the digit-list version on the corpus, or a verifier on the list version rejects a valid corpus signature |
| `benchVerify --wots CORPUS`, `benchVerify-native --wots CORPUS` | `Formal` | the paired whole-range WOTS reader (`readWots`) groups the corpus's WOTS values differently from the per-node reader, or a verifier on the per-node reader rejects a valid corpus signature |
| `benchVerify --siblings CORPUS`, `benchVerify-native --siblings CORPUS` | `Formal` | the whole-range path reader (`climbBuffer`) or the per-node reader gives a root other than the public key's, or a verifier on the per-node reader rejects a valid corpus signature |
| `benchVerify --final CORPUS`, `benchVerify-native --final CORPUS` | `Formal` | the authentication path climbed with full final rounds (`climbPackedUsing permute`) gives a root other than the public key's, or a verifier built on it rejects a valid corpus signature |
| `benchVerify --paths CORPUS`, `benchVerify-native --paths CORPUS` | `Formal` | the packed authentication-path loop (`climbPath`) or the node-by-node loop (`climbLoop`) gives a root other than the public key's on the corpus's valid signatures |
| `benchVerify --cached CORPUS`, `benchVerify-native --cached CORPUS` | `Formal` | `verifyCached` disagrees with `verifyBuffer` on the corpus, a repeated check changes the cached path, a cache hit with a wrong expected root is accepted or changes the cache, or a sequence of checks gives different results from the uncached verifier |
| `benchVerify --batch CORPUS`, `benchVerify-native --batch CORPUS` | `Formal` | `verifyMany` disagrees with the corpus's expected verdicts, with all-valid batches of 0–17 signatures, or with a group of eight in which one lane has a corrupted signature or an out-of-range index |
| `benchVerify --chains`, `benchVerify-native --chains` | `Formal` | the three-step `Chains3.endpoints` differs from the general `Leaf8.endpoints8` on 1–9 chained groups of eight, cycling through all 72 chain addresses, or on any of 101 timed runs of 288 groups |
| `benchVerify --block`, `benchVerify-native --block` | `Formal` | the shared-input WOTS leaf source differs from `LeafBatch.run8` for seeds of 32, 95, 96 or 97 bytes, or `BlockTree.full` or `BlockTree.opening` differs from the four-way block builder at 17 block offsets and selected leaves |
| `benchVerify --leaves`, `benchVerify-native --leaves` | `Formal` | four- or eight-leaf WOTS generation, or the per-block templates (`generateTree`), differs from leaf-by-leaf `wotsPkNode`, on tails of 0–16 leaves, seeds around the rate boundary, a short public seed and leaf indices across byte boundaries |
| `scripts/fuzz_sign.py`, `scripts/fuzz_verify.py` | `Formal differential campaign` | fast Lean, the reference runner, `evm/xmss.py`, leanVM or the Solidity verifier disagree |

### The CPU-specific build

`python3 -m hashsig_tools.native` builds `fast-native`. It recompiles the C that Lean generated
for the four-way and eight-way Keccak kernels with `-march=native` and LLVM's SLP vectorizer forced
on, and the scalar permutation (`HashSigTools.Fast.Keccak`) with `-march=native` alone, so it can use
native rotate and AND-NOT instructions. On AVX-512 hosts the scalar module also gets
`-mprefer-vector-width=256`, to avoid 512-bit stores when `permuteThree` clears its unused lanes. The eight-way module is compiled there with a shallower SLP search and LLVM's `-greedy-reverse-local-assignment`, which keep its 232 fixed rotations at full vector width and cut its vector stack accesses from 239 to 141; the definitions and proofs are unchanged. Key generation, the randomizer search and verification use these kernels. On a host with AVX-512 it also re-elaborates `HashSigTools.Fast.Chain8` with
`hashsig.eightChains=true`, so WOTS chains are advanced eight at a time instead of four. That is the
one Lean definition in which `fast-native` can differ from `fast`. The proofs are checked with the
switch `false`. They cover both values because the switch is `opaque`. Its readers are `Chain8.batch8`,
the shared `Tree8.hash`, `Fast.Chains3.endpoints` and `Fast.Recover.run`, and `Chain8.batch8_eq`,
`Tree8.hash_eq`, `Chains3.endpoints_eq` and `Recover.run_eq` are proved by cases on it. `Tree8`
and `Recover` are not re-elaborated. On AVX-512 hosts `Fast.Chains3` is re-elaborated with
`compiler.small=50000` only, an inlining setting, so the fused step transitions (`transition` for key generation, `recoverTransition` for verification) inline both round
groups, and its C is compiled with 512-bit vectors and SLP forced on, like the shared kernels. All
three read the value from the C global that `Chain8`'s object defines. The script prints which schedule it chose, and the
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
