import Runner.Protocol
import Fast.SigningBlock
import Fast.BatchVerify

/-!
Verification timing on a corpus, with a regression gate against a scalar permutation baseline, and
cross-checked timings of the leaf, parent and signing-block builders. The 143-bit layout experiments
were removed with the port to 160-bit parameters; they return with the 20-byte layout work.
-/

open Lean leanXMSS leanXMSS.Spec leanXMSS.Runner

private def regressionMultiplier : Float := 7

private def median (samples : Array Nat) : Float :=
  (samples.qsort (· < ·))[samples.size / 2]!.toFloat / 1000

private def time {α : Type} (action : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let result := action ()
  let finish ← IO.monoNanosNow
  return (result, finish - start)

private def packedLoop (count seed : Nat) : FastKeccak.Packed := Id.run do
  let mut state := { FastKeccak.pack (Vector.replicate 25 0) with a00 := seed.toUInt64 }
  for _ in [:count] do
    state := FastKeccak.permute state
  return state

private def verificationRow (line : String) : Except String (Option (Bytes × Bytes × Bytes × Bool)) := do
  let row ← Json.parse line
  let request ← row.getObjVal? "request"
  if (← request.getObjValAs? String "op") ≠ "verify" then return none
  let (pk, m, sig) ← verificationInput request
  return some (pk, m, sig, ← row.getObjValAs? Bool "expected")

private def bench (pk m sig : Bytes) (buffer : ByteArray) (baseline : Float) : IO Bool := do
  let mut reference := #[]
  for _ in [:10] do
    let (accepted, wall) ← time fun _ ↦ Ref.verify Keccak.keccakF1600 pk m sig
    unless accepted do throw (IO.userError "reference signature failed verification")
    reference := reference.push wall
  let mut total := #[]
  for i in [:201] do
    let (accepted, wall) ← time fun _ ↦ Fast.verify pk m sig
    unless accepted do throw (IO.userError "benchmark signature failed verification")
    if i > 0 then total := total.push wall
  let mut buffered := #[]
  for i in [:201] do
    let (accepted, wall) ← time fun _ ↦ Fast.verifyBuffer pk m buffer
    unless accepted do throw (IO.userError "benchmark signature failed buffer verification")
    if i > 0 then buffered := buffered.push wall
  let fast := median total
  let bufferedTime := median buffered
  let e := toNat (sig.take 4)
  IO.println s!"index {e}: reference {median reference} µs, fast {fast} µs ({fast / baseline}× scalar baseline), buffered {bufferedTime} µs"
  return max fast bufferedTime ≤ regressionMultiplier * baseline

private def timePair {α : Type} (i : Nat) (left right : Unit → α) :
    IO ((α × Nat) × (α × Nat)) := do
  if i % 2 == 0 then
    let x ← time left
    let y ← time right
    return (x, y)
  else
    let y ← time right
    let x ← time left
    return (x, y)

/-- Exercise the specialized and fallback compression layouts, including noncanonical
high words, independently of WOTS and the reference fixtures. -/
private def checkCompression : IO Unit := do
  for len in [41, 42, 43] do
    let header := (List.range len).map Nat.toUInt8
    for n in [79, 80, 81] do
      let nodes := (List.range n).map fun i ↦
        (⟨i.toUInt64, ~~~i.toUInt64, 0xFEEDFACE00000000 ||| i.toUInt64⟩ : Fast.Node)
      unless Fast.VerifyCompression.digest header nodes == FastKeccak.Compression.digest header nodes do
        throw (IO.userError s!"compression mismatch at header length {len}, node count {n}")

private def checkBatch (xs : List Fast.Verification) (expected : List Bool) : IO Unit := do
  -- Exercise the vector algorithm even if the build selects the individual verifier.
  unless Fast.verifyMany xs == expected && Fast.Batch.groups xs [] == expected do
    throw (IO.userError s!"batch result or order mismatch at size {xs.length}")

private def benchBatches (rows : List (Fast.Verification × Bool)) : IO Unit := do
  checkCompression
  checkBatch (rows.map Prod.fst) (rows.map Prod.snd)
  let valid := (rows.filter Prod.snd).map Prod.fst
  if valid.isEmpty then throw (IO.userError "verification corpus had no valid signatures")
  let xs := ((List.replicate 16 (valid.take 16)).flatten.take 16)
  let expected := List.replicate 16 true
  for n in [:17] do
    checkBatch (xs.take n) (expected.take n)
  for i in [:16] do
    let reject := expected.set i false
    -- A length failure exercises the scalar remainder of a mixed group.
    checkBatch (xs.modify i fun x ↦ { x with signature := ByteArray.empty }) reject
    -- A changed final sibling reaches the root comparison in the selected lane.
    checkBatch (xs.modify i fun x ↦
      { x with signature := (x.signature.data.toList.modify (SIG - 1) (· ^^^ 1)).toByteArray }) reject
  let mut individual := #[]
  let mut many := #[]
  for i in [:81] do
    let ((a, ta), (b, tb)) ← timePair i
      (fun _ ↦ xs.map Fast.Verification.verify) (fun _ ↦ Fast.verifyMany xs)
    unless a == expected && b == expected do throw (IO.userError "valid batch rejected")
    if i > 0 then
      individual := individual.push ta
      many := many.push tb
  IO.println s!"16 signatures, µs per signature: individual {median individual / 16}, verifyMany {median many / 16}"

/-- Seed lengths around the SHAKE256 rate of 136 bytes, for the input `P ++ address ++ S` with an
`N`-byte public seed and a 22-byte address: at the middle length the input fills one block exactly. -/
private def rateSeeds : List Nat := [135, 136, 137].map (· - (N + 22))

/-- Check the complete prefix before height and step fields are added. -/
private def checkHeaders : IO Unit := do
  for size in [N - 1, N, N + 1] do
    let P := (List.range size).map fun i ↦ (31 * i + 127).toUInt8
    for kind in [CHAIN, TREE, 255, 256, 257] do
      for leaf in [0, 255, 256, 2^16, 2^24, 2^32 - 1, 2^32 + 7] do
        let actual := Fast.verifyHeader P kind leaf
        let expected := FastKeccak.singleInit (Fast.headerPrefix P kind leaf).toArray
        unless FastKeccak.unpack actual == FastKeccak.unpack expected do
          throw (IO.userError s!"header mismatch for seed length {size}, kind {kind}, leaf {leaf}")

/-- Compare all digest words, including nonstandard field lengths. -/
private def checkMessage : IO Unit := do
  let field := fun off n ↦ (List.range' off n).map Nat.toUInt8
  for size in [N - 1, N, N + 1] do
    for len in [MSG_LEN - 1, MSG_LEN, MSG_LEN + 1, 52] do
      for e in [0, 0x12345678, 2^32 - 1, 2^32 + 7] do
        let P := field 1 size
        let root := field 41 N
        let m := field 81 len
        let R := field 161 N
        let expected := FastKeccak.keccak256Short (Gen.digestInput P root e m R)
        unless Fast.messageDigest P root e m R == expected do
          throw (IO.userError s!"digest mismatch for seed length {size}, message length {len}, leaf {e}")

/-- Compare the entire
ordered list, including tails and SHAKE inputs on either side of one rate block. -/
private def benchLeaves : IO Unit := do
  checkHeaders
  checkMessage
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  let one := fun p s first count ↦ (List.range count).map fun i ↦ Fast.wotsPkNode p s (first + i)
  let eight := Fast.LeafBatch.generate
  let prepared := Fast.LeafBatch.generateTree
  let check := fun (a b : List Fast.Node) (first : Nat) ↦ do
    unless a.map Fast.writeNode == b.map Fast.writeNode do
      throw (IO.userError s!"WOTS leaf mismatch starting at {first}")
  let checkPaths := fun p seed first count ↦ do
    let expected := one p seed first count
    check expected (eight p seed first count) first
    check expected (prepared p seed first count) first
  for count in [:17] do
    checkPaths P S (2 ^ H - count) count
  for size in rateSeeds do
    checkPaths P (List.replicate size 1) 1022 13
  checkPaths (P.drop 1) S 0 8
  for boundary in [256, 65536, 16777216] do
    checkPaths P S (boundary - 4) 9
  let count := 32
  let mut single := #[]
  let mut eightTimes := #[]
  let mut preparedTimes := #[]
  for i in [:101] do
    let first := i * count
    let (a, t) ← time fun _ ↦ one P S first count
    let ((c, v), (d, w)) ← timePair i (fun _ ↦ eight P S first count) (fun _ ↦ prepared P S first count)
    check a c first
    check a d first
    if i > 0 then
      single := single.push t
      eightTimes := eightTimes.push v
      preparedTimes := preparedTimes.push w
  IO.println s!"{count} WOTS leaves: individual {median single} µs, eight {median eightTimes} µs, prepared {median preparedTimes} µs"

/-- Scalar control for a single signing block. Use the same packed inputs as
the fast builder and recompute the global parent addresses independently. -/
private def scalarTree (header : FastKeccak.Packed) (first : Nat) (leaves : Array Fast.Node) :
    List (Array Fast.Node) := Id.run do
  let mut levels := [leaves]
  for z in [1:CACHED + 1] do
    let low := levels.getLastD #[]
    let high := (List.range (low.size / 2)).map fun i ↦
      Fast.parentHash header z (first / 2 ^ z + i)
        (low.getD (2 * i) ⟨0, 0, 0⟩) (low.getD (2 * i + 1) ⟨0, 0, 0⟩)
    levels := levels ++ [high.toArray]
  return levels

/-- Isolate the 1,023 parent hashes from WOTS generation and randomizer search. -/
private def benchParents : IO Unit := do
  let header := FastKeccak.singleInit (Fast.treePrefix (List.replicate N 0)).toArray
  let count := 2 ^ CACHED
  let leaves : Array Fast.Node := ((List.range count).map fun i ↦
    ⟨i.toUInt64, (3 * i).toUInt64, (7 * i).toUInt32.toUInt64⟩).toArray
  let mut scalar := #[]
  let mut batched := #[]
  for i in [:101] do
    let first := (if i == 100 then 2 ^ H - count else i * count)
    let one := fun _ : Unit ↦ scalarTree header first leaves
    let four := fun _ : Unit ↦ Fast.merkleNodes header first CACHED leaves
    let ((a, t), (b, u)) ← timePair i one four
    let encode := fun (xs : List (Array Fast.Node)) ↦ xs.map fun level ↦ level.map Fast.writeNode
    unless encode a == encode b do throw (IO.userError s!"parent mismatch in block starting at {first}")
    if i > 0 then
      scalar := scalar.push t
      batched := batched.push u
  IO.println s!"{count - 1} parents: scalar {median scalar} µs, batched {median batched} µs"

private def measureBlock {α : Type} (f : Unit → α) : IO (α × Nat × Nat) := do
  let start ← IO.getNumHeartbeats
  let (out, t) ← time f
  return (out, t, (← IO.getNumHeartbeats) - start)

/-- Compare the general parent builder with cached and single-use
block construction. Check every retained node and the selected path. -/
private def benchBlock : IO Unit := do
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  for size in 32 :: rateSeeds do
    let seed := List.replicate size (1 : UInt8)
    let start := 2 ^ 32 - 8
    let src := Fast.LeafBatch.treeSource P seed start
    let batch := (FastKeccak.Tree8.next src).1
    -- Leaf by leaf, independently of `run8`, which `treeSource` is built from.
    let expected := (List.range 8).map fun i ↦ Fast.writeNode (Fast.wotsPkNode P seed (start + i))
    let encode := fun b ↦ (FastKeccak.Tree8.prepend b []).map Fast.writeNode
    unless encode batch == expected do
      throw (IO.userError s!"WOTS input mismatch at seed length {size}")
  let header := FastKeccak.singleInit (Fast.treePrefix P).toArray
  let mut oldTimes := #[]
  let mut fullTimes := #[]
  let mut pathTimes := #[]
  for i in [:17] do
    let count := 2 ^ CACHED
    let first := if i == 0 then 2 ^ H - count else (i-1) * count
    let e := first + ([1023, 0, 7, 8, 15, 16, 31, 32, 511, 512].getD (i % 10) 0)
    let pick := fun z ↦ (e / 2 ^ z).xor 1 - first / 2 ^ z
    let old := fun _ : Unit ↦ Fast.merkleNodes header first CACHED
      (Fast.LeafBatch.generate P S first count).toArray
    let full := fun _ : Unit ↦ Fast.BlockTree.full P S first
    let single := fun _ : Unit ↦ Fast.BlockTree.opening P S first pick
    let ((a, t, x), (b, u, y), (path, v, w)) ←
      if i % 2 == 0 then do
        let a ← measureBlock old
        let b ← measureBlock full
        let c ← measureBlock single
        pure (a, b, c)
      else do
        let c ← measureBlock single
        let b ← measureBlock full
        let a ← measureBlock old
        pure (a, b, c)
    let encode := fun (xs : List (Array Fast.Node)) ↦ xs.map fun level ↦ level.map Fast.writeNode
    let par := Fast.BlockTree.parallel P S first 5
    unless encode a == encode b && encode b == encode par &&
        path == Fast.BlockTree.path pick CACHED 0 a do
      throw (IO.userError s!"WOTS tree mismatch at {e}")
    if i == 0 then
      IO.println s!"Block heartbeats: previous {x}, retained {y}, single {w}"
    else
      oldTimes := oldTimes.push t
      fullTimes := fullTimes.push u
      pathTimes := pathTimes.push v
  IO.println s!"WOTS block (µs): previous {median oldTimes}, retained {median fullTimes}, single {median pathTimes}"

private def wideLoop (count : Nat) (w : FastKeccak.Eight.Wide) : FastKeccak.Eight.Wide := Id.run do
  let mut s := w
  for _ in [:count] do
    s := FastKeccak.Eight.permuteWide s
  return s

private def chainLoop (t : FastKeccak.Eight.Wide) (count : Nat) (x : FastKeccak.Chain8.Nodes8) :
    FastKeccak.Chain8.Nodes8 := Id.run do
  let mut s := x
  for j in [:count] do
    s := FastKeccak.Chain8.runNodes (Fast.LeafBatch.withHeight8 t (j % V)) s 0 (W - 1)
  return s

/-- The floor under a WOTS leaf: eight interleaved permutations, and one chain of each of eight
leaves (`W - 1` steps) as `Fast.LeafBatch.leaf8With` runs it. -/
private def benchKernels : IO Unit := do
  let z := FastKeccak.pack (Vector.replicate 25 0)
  let start := FastKeccak.Eight.interleave ⟨⟨z, z, z, z⟩, ⟨z, z, z, z⟩⟩
  let t := FastKeccak.Eight.interleave ((⟨⟨0, 1, 2, 3⟩, ⟨4, 5, 6, 7⟩⟩ : FastKeccak.Eight Nat).map
    (Fast.chainHeader ((List.range N).map Nat.toUInt8)))
  let x : FastKeccak.Chain8.Nodes8 := ⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19, 20, 21, 22, 23, 24⟩
  let count := 4000
  let mut wide := #[]
  let mut chains := #[]
  for i in [:6] do
    let (w, tw) ← time fun _ ↦ wideLoop count start
    let (y, ty) ← time fun _ ↦ chainLoop t count x
    if i > 0 then
      wide := wide.push tw
      chains := chains.push ty
    if i == 0 then IO.println s!"(checksums {(FastKeccak.Eight.get0 w).a00} {y.lo0})"
  IO.println s!"eight-way permutation {median wide / count.toFloat} µs, eight {W - 1}-step chains {median chains / count.toFloat} µs"

def main (args : List String) : IO Unit := do
  if args == ["--kernels"] then return ← benchKernels
  if args == ["--leaves"] then return ← benchLeaves
  if args == ["--block"] then return ← benchBlock
  if args == ["--parents"] then return ← benchParents
  let (file, check) ← match args with
    | [file] => pure (file, false)
    | [file, "--check"] => pure (file, true)
    | _ => throw (IO.userError "expected --kernels, --leaves, --parents, --block or the verification corpus path and optional --check")
  let count := 65536
  let mut samples := #[]
  let mut lane : UInt64 := 0
  for seed in [:6] do
    let (state, elapsed) ← time fun _ ↦ packedLoop count seed
    lane := lane ^^^ state.a00
    if seed > 0 then samples := samples.push elapsed
  let permutation := median samples / count.toFloat
  -- A valid signature uses one digest, 80 chain steps, 13 compression blocks, and 32 parents.
  let baseline := 126 * permutation
  IO.println s!"packed Keccak-f: {permutation} µs per permutation (lane checksum {lane})"
  IO.println s!"126-permutation scalar baseline: {baseline} µs, regression budget: {regressionMultiplier * baseline} µs"
  let data ← IO.FS.readFile file
  let mut rows := #[]
  let mut withinBudget := true
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    let some (pk, m, sig, expected) ← IO.ofExcept (verificationRow line) | continue
    let x : Fast.Verification := ⟨pk, m, sig.toByteArray⟩
    rows := rows.push (x, expected)
    if expected then
      let ok ← bench pk m sig x.signature baseline
      withinBudget := withinBudget && ok
    else if x.verify then throw (IO.userError "invalid buffer signature accepted")
  benchBatches rows.toList
  if check && !withinBudget then
    throw (IO.userError s!"list or buffer verification exceeded {regressionMultiplier}× the scalar baseline")
