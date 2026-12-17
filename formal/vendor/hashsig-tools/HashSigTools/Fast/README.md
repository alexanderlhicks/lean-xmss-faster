# Fast Keccak: what is proved and what is trusted

`HashSigTools.Reference` is the readable Keccak-f[1600], Keccak-256 and SHAKE256. It imports
only Init. `HashSigTools.Fast` holds the faster versions that the signature runners execute.
Each fast function has a proved equality to the readable one for every input.

## The fast functions and their equalities

| Fast function | Readable function | Theorem |
| --- | --- | --- |
| `FastKeccak.keccakF1600`: packs the state into 25 `UInt64` fields, runs the 24 rounds as six groups of four, and unpacks | `Keccak.keccakF1600` | `FastKeccak.keccakF1600_eq : @keccakF1600 = @Keccak.keccakF1600` ([Proof/Keccak.lean](../Proof/Keccak.lean)) |
| `FastKeccak.keccak256Short`: a sparse single block for inputs under 128 bytes, and full 136-byte blocks absorbed into packed lanes otherwise | `Keccak.keccak256` | `keccak256Short_eq` ([Proof/SingleBlock.lean](../Proof/SingleBlock.lean)) and `keccak256Array_eq` ([Absorb.lean](Absorb.lean)) |
| `FastKeccak.shake256`: absorbs into packed lanes and writes output bytes from the lanes | `Keccak.shake256` | `shake256_eq` ([Proof/Shake.lean](../Proof/Shake.lean)), for every input and output length |
| `FastKeccak.permute4`: four independent states interleaved lane by lane, with the scalar round applied to each. `wideRounds` and `pairRounds` hold the round bodies out of line, and the transposes are inlined into callers | four calls of `permute` | `permute4_eq : permute4 x = x.map permute` ([Proof/Four.lean](../Proof/Four.lean)) |
| `FastKeccak.Eight.permute8`: eight independent states interleaved lane by lane in 512-bit groups, with the scalar round applied to each | eight calls of `permute` | `Eight.permute8_eq : permute8 x = x.map permute` ([Proof/Eight.lean](../Proof/Eight.lean)) |
| `FastKeccak.mapInFours`: maps a list in batches of four, then one at a time for the remainder | `List.map` | `mapInFours_eq`, given a batch function equal to the single one |
| `FastKeccak.Compression.digest`: absorbs a header and 18-byte nodes as whole lanes, four nodes to nine lanes | `keccak256Short` of the header and the nodes' bytes | `Compression.digest_eq` ([Proof/Compression.lean](../Proof/Compression.lean)), for every number of nodes and every padding case |
| `FastKeccak.Chain18.run`: advances four 18-byte hash chains through a range of steps, keeping the four states interleaved between permutations | each chain stepped on its own with `Chain18.chainStep` | `Chain18.run_eq` ([Proof/Chain18.lean](../Proof/Chain18.lean)), for every start and step count |
| `FastKeccak.ShakeChains.endpoints`: squeezes SHAKE256 as lanes, unpacks nine lanes into four 18-byte nodes, including groups that cross a rate block, and runs each four from step zero with `Chain18.run` | the SHAKE256 output split into 18-byte nodes, each stepped on its own | `ShakeChains.starts_eq` ([Proof/ShakeChains.lean](../Proof/ShakeChains.lean)): the unpacked nodes serialize to exactly `shake256 data (groups * 72)`. `endpoints_eq`: each endpoint is its own node folded through the steps with its own chain index |
| `FastKeccak.Chain8.run`: advances eight 18-byte hash chains through a range of steps, keeping the templates and states interleaved | each chain stepped on its own with `Chain18.chainStep` | `Chain8.run_eq` ([Proof/Chain8.lean](../Proof/Chain8.lean)), for every start and step count |
| `FastKeccak.Chain8.endpoints`, `endpointWords`: like `ShakeChains.endpoints`, but take two nine-lane groups at a time through `batch8` and finish an unpaired group with the four-way kernel. `batch8` runs `Chain8.run` when the build-time switch `Chain8.eightChains` is true, and two `Chain18.run` batches otherwise | `ShakeChains.endpoints`, and the grouped words of `ShakeChains.consume` | `Chain8.endpoints_eq`, `endpointWords_eq`. `batch8_eq` holds for both values of `eightChains`, which is `opaque`, so the proof never uses its value |
| `FastKeccak.Leaf8.squeeze8`, `absorb8`, `compress8`: eight independent SHAKE256 squeezes and Keccak-256 compressions through `Eight.permute8`, passing fixed-length streams of packed blocks between stages. `endpoints8` and `first32` pack chain endpoints straight into those blocks; `first32With` and `packEndpoints` let a scheme substitute its own endpoint function (XMSS's three-step `Chains3.endpoints`) | eight scalar squeezes and absorptions | `Leaf8.squeeze8_eq`, `absorb8_eq`, `compress8_eq` ([Proof/Leaf8.lean](../Proof/Leaf8.lean)); each scheme proves its block layout against its list path |
| `FastKeccak.Tree8.build`, `reduceRow`: reduce 8·2^n WOTS leaves to eight nodes, hashing each pair of leaf batches straight into eight parents (`Tree8.hash`). With `keep` they return every row for a reusable tree; without it, only the requested sibling per row. `Tree8.hash` uses `Eight.permute8` when `Chain8.eightChains` is true and two `permute4` calls otherwise | scalar parent hashes over arrays, with array lookups for the siblings (`Tree8.model`) | `Tree8.build_eq` ([Proof/Tree8.lean](../Proof/Tree8.lean)), for any block function, sibling choice and consumer. `hash_eq` is proved by cases on the switch |
| `FastKeccak.Leaf8.withLeaf`: sets the four-byte key-pair index in a SHAKE input block, WOTS chain template or compression header packed once per tree (`Leaf8.Templates`, `readHeader`, `prependPacked`) | packing the whole input or header again for each leaf | `withLeaf_shakeBlock`, `withLeaf_popRate`, `withLeaf_readHeader`, `withLeaf_singleInit` ([Proof/LeafInput.lean](../Proof/LeafInput.lean)), when the index starts at byte 28 |
| `FastKeccak.Leaf8.mapBatches`: maps a list of leaf indices eight at a time through a batch function, with a tail function for the remainder | `List.map` | `mapBatches_eq`, given batch and tail functions equal to the single one |
| `FastKeccak.Eight.firstEight`, `middleEight`, `lastEight`: the three eight-round groups of the eight-way permutation, each taking the round-group function so a consumer can fuse the groups on either side of a digest | `permuteWide` as one block | `Eight.permute8_eq` ([Proof/Eight.lean](../Proof/Eight.lean)) unfolds them |
| `FastKeccak.permuteThree`: all 24 rounds, keeping only output lanes 0–2 and zeroing the rest, so the compiler can drop the unused rotations and chi outputs of the last round. Only for a terminal output that is read as an 18-byte node, never as an intermediate sponge state | `firstThree (permute a)` | `permuteThree_eq` ([Proof/Keccak.lean](../Proof/Keccak.lean)), by `rfl` |
| `FastKeccak.Chain18.addressWord`: the low four bytes of an address component in big-endian order, computed with fixed-width `UInt32` shifts; `counterLane` and the consumers' height lanes use it | the byte-by-byte encoding from `Nat` shifts | `Chain18.addressWord_eq`, `counterLane_eq` ([Proof/Chain18.lean](../Proof/Chain18.lean)) |
| `FastKeccak.Chain.recover`: groups hash chains by their starting step, advances each group of four to a common step, then finishes the four together | each chain advanced on its own to the endpoint | `Chain.recover_eq` ([Proof/Chains.lean](../Proof/Chains.lean)), given a four-way step equal to four scalar steps. `grouped_eq` shows the result is in input order for any grouping |

The proofs use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Each consumer's
`AxiomsCheck.lean` checks every `HashSigTools` declaration it imports.

## Running the readable functions at fast speed

[Csimp.lean](Csimp.lean) proves `@Keccak.keccakF1600 = @FastKeccak.keccakF1600`,
`@Keccak.keccak256 = @FastKeccak.keccak256Short` and `@Keccak.shake256 = @FastKeccak.shake256`
as `@[csimp]` theorems. Code compiled after importing it calls the fast functions where its
source names the readable ones. The substitution only applies to code compiled after the
import. `Keccak.keccak256` itself and anything else compiled earlier keep the readable
permutation.

[Tests/Csimp.lean](../Tests/Csimp.lean) checks both directions on the IR that Lean's compiler
produced. Probes that name the readable functions must reach `FastKeccak.permute` and never
`Keccak.round`. The readable `Keccak.keccak256` and `Keccak.shake256` must still reach
`Keccak.round`. [CompiledCalls.lean](../Runner/CompiledCalls.lean) performs the check by following
every call in the IR.

The runners never import this module. It imports `HashSigTools.Proof`, which neither runner's
import check allows. The reference runner's check also rejects any `@[csimp]` theorem. The
differential campaigns therefore compare two separately compiled programs.

## What the executables trust

The theorems are about Lean definitions. A runner executes the compiled code of those
definitions, which adds the following to the trusted computing base:

- Lean's compiler, from definitions through IR to C.
- Lean's runtime and the toolchain's built-in implementations of `UInt8`, `UInt64`, `Nat`,
  `List`, `Array` and `ByteArray` operations. These are `@[extern]` functions in `Init`, which
  the import checks exempt along with `Lean` and `Std`.
- The C compiler and linker shipped with Lean, and the C library.
- The runner's JSON line protocol, which parses hex input and prints results. It has no proof.
  Malformed requests produce errors, and the corpora and campaigns exercise it.

The import checks enforce two further limits. Neither runner may link an `@[extern]` or
`@[implemented_by]` override outside the toolchain, other than Lean's generated constructor
index. The reference runner may not link an `@[csimp]` substitution.
`python3 -m hashsig_tools.linkcheck` confirms that no symbol defined by any archive outside the
toolchain appears in an executable. Lake passes every dependency's `extern_lib` to the linker
whether or not it is used.

## The CPU-specific build

`python3 -m hashsig_tools.native` builds `fast-native` from Lake's own link arguments, replacing
the objects of at most five modules and leaving Lake's build untouched:

- [Keccak.lean](Keccak.lean): the scalar permutation, recompiled with `-march=native` only, so the
  compiler can use native rotates and AND-NOT (`rorx`, `andn` on x86). The SLP vectorizer is not
  forced here, because vectorizing the lanes of a single state adds shuffles. On AVX-512 hosts it also gets
  `-mprefer-vector-width=256`, to avoid 512-bit stores when `permuteThree` clears its unused lanes.
- [Four.lean](Four.lean): the C Lean generated is recompiled with `-march=native`, 256-bit
  vectors and LLVM's SLP vectorizer forced on.
- [Eight.lean](Eight.lean): recompiled the same way with 512-bit vectors. On AVX-512 hosts the
  module is first re-elaborated with `compiler.small=50000`, a code-generation setting that
  changes inlining, not definitions, and compiled with a shallower SLP search
  (`-slp-recursion-max-depth=20` instead of 24, which keeps all 232 fixed rotations at full vector
  width) and LLVM's `-greedy-reverse-local-assignment` register allocation, which shortens live
  ranges and cut the vector stack accesses in `eightRounds` from 239 to 141.
- [Chain8.lean](Chain8.lean), on AVX-512 hosts only: re-elaborated with
  `hashsig.eightChains=true`, so `Chain8.eightChains` evaluates to `true` and `batch8` takes the
  eight-way schedule, then compiled with 512-bit vectors. Elsewhere it keeps Lake's object and the
  four-way schedule.
- A consumer's `Fast/Chains3.lean`, on AVX-512 hosts only and only if the consumer has that module
  (leanXMSS does, leanSPHINCS does not): re-elaborated with `compiler.small=50000` so the fused WOTS
  step transition inlines both round groups, then compiled with 512-bit vectors. This is the one
  consumer module the native build names; it reads `Chain8.eightChains` through the same exported
  global as the shared modules.

The script prints which chain schedule it selected. On a host without AVX-512, `fast-native`
runs the same Lean definitions as `fast`. On an AVX-512 host it runs one different definition,
the value of the `opaque` switch `eightChains`. The proofs are checked once, in Lake's build, where
the switch is `false`. They still apply to the eight-way build because the kernel cannot unfold an
`opaque` constant, so no proof depends on its value: `batch8_eq` and `Tree8.hash_eq` are proved by
cases on it. `Tree8.hash` and consumer modules that branch on the switch are not re-elaborated.
Their compiled code reads the value from the C global that `Chain8`'s object defines, so they
follow the re-elaborated value. This is
an argument about the proofs, not a check of the re-elaborated module, which contains definitions
only and is type-checked again when it is re-elaborated.

The vector instructions come from LLVM and have no proof. The consumers replay their corpora
through `fast-native`, and their campaigns compare it with the reference runner, Python and
leanVM. The result is specific to the CPU that built it, so rebuild and replay on each machine.

## What is not covered

- Timing and other side channels. Nothing here is designed or checked to run in constant time.
- Erasing secrets from memory. Lean's runtime frees memory without clearing it.
- Resource use. The consumers' runner checks bound memory and start-up time on their corpora.
