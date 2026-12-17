import Runner.Protocol
import Fast.CachedVerify
import Fast.MixedRecover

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

private def bench (line : String) (baseline : Float) : IO (Option Bool) := do
  let parsed : Except String (Option (Bytes × Nat × Bytes × Bytes)) := do
    let row ← Json.parse line
    let request ← row.getObjVal? "request"
    if (← request.getObjValAs? String "op") ≠ "verify" then return none
    let input ← verificationInput request
    if !(← row.getObjValAs? Bool "expected") then
      let (pk, e, m, sig) := input
      if Fast.verifyBuffer pk e m sig.toByteArray then throw "invalid buffer signature accepted"
      return none
    return some input
  let inputs ← IO.ofExcept parsed
  let some (pk, e, m, sig) := inputs | return none
  let mut reference := #[]
  for _ in [:10] do
    let (accepted, wall) ← time fun _ ↦ Ref.verify Keccak.keccakF1600 pk e m sig
    unless accepted do throw (IO.userError "reference signature failed verification")
    reference := reference.push wall
  let mut total := #[]
  let mut digest := #[]
  let mut chains := #[]
  let mut compress := #[]
  let mut climb := #[]
  for i in [:201] do
    let (accepted, wall) ← time fun _ ↦ Fast.verify pk e m sig
    unless accepted do throw (IO.userError "benchmark signature failed verification")
    let root := pk.take N
    let P := pk.drop N
    let (some ds, d) ← time (fun _ ↦ Fast.checkedDigits P root e m (sig.take N))
      | throw (IO.userError "unexpected digit weight")
    let ((ends, path), c) ← time fun _ ↦ Fast.endpointsAndPath P e (sig.drop N) ds
    let (leaf, w) ← time fun _ ↦
      Fast.VerifyCompression.digest (Fast.VerifyCompression.prepare P e ends)
    let (top, a) ← time fun _ ↦ Fast.climb P leaf e path
    unless top == root && ds.sum == T do throw (IO.userError "phase result disagreed")
    if i > 0 then
      total := total.push wall
      digest := digest.push d
      chains := chains.push c
      compress := compress.push w
      climb := climb.push a
  let buffer := sig.toByteArray
  let mut buffered := #[]
  for i in [:201] do
    let (accepted, wall) ← time fun _ ↦ Fast.verifyBuffer pk e m buffer
    unless accepted do throw (IO.userError "benchmark signature failed buffer verification")
    if i > 0 then buffered := buffered.push wall
  let fast := median total
  IO.println s!"index {e}: reference {median reference} µs, fast {fast} µs ({fast / baseline}× scalar baseline), buffered {median buffered} µs"
  IO.println s!"  digest {median digest} µs, chains {median chains} µs, compression {median compress} µs, path {median climb} µs"
  return some (fast ≤ regressionMultiplier * baseline)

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

open FastKeccak in
private def chainLoop (endpoints : Nat → Four Fast.Node → Four Fast.Node → Packed)
    (seed : Packed) (count : Nat) : Packed := Id.run do
  let mut x := seed
  for i in [:count] do
    let lo := ShakeChains.unpackFour x.a00 x.a01 x.a02 x.a03 x.a04 x.a05 x.a06 x.a07 x.a08
    let hi := ShakeChains.unpackFour x.a09 x.a10 x.a11 x.a12 x.a13 x.a14 x.a15 x.a16 x.a17
    x := endpoints (8 * (i % 9)) lo hi
  return x

open FastKeccak in
/-- Feed each group back as the next eight inputs, cycling through all 72
chain addresses. Compare every prefix of the first cycle before timing. -/
private def benchChains : IO Unit := do
  let P := (List.range N).map Nat.toUInt8
  let header := Fast.chainHeader P (2 ^ H - 1)
  let general := chainLoop (Leaf8.endpoints8 (Fast.withHeight header) (W - 1))
  let fixed := chainLoop (Fast.Chains3.endpoints header)
  let check := fun a b ↦ do
    unless unpack a == unpack b do throw (IO.userError "WOTS chain mismatch")
  let seed := permute header
  for n in [1:10] do
    check (general seed n) (fixed seed n)
  let count := 9 * 32
  let mut oldTimes := #[]
  let mut newTimes := #[]
  for i in [:101] do
    let start := { seed with a00 := i.toUInt64 }
    let ((a, t), (b, u)) ← timePair i (fun _ ↦ general start count) (fun _ ↦ fixed start count)
    check a b
    if i > 0 then
      oldTimes := oldTimes.push t
      newTimes := newTimes.push u
  IO.println s!"{count * 8} WOTS chains: general {median oldTimes} µs, three-step {median newTimes} µs"

/-- The single-leaf control already uses four-way chains. Compare the entire
ordered list, including tails and SHAKE inputs on either side of one rate block. -/
private def benchLeaves : IO Unit := do
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  let one := fun p s first count ↦ (List.range count).map fun i ↦ Fast.wotsPkNode p s (first + i)
  let four := fun p s first count ↦ FastKeccak.mapInFours (Fast.wotsPkNode p s)
    (Fast.LeafBatch.run p s) (List.range' first count)
  let eight := Fast.LeafBatch.generate
  let prepared := Fast.LeafBatch.generateTree
  let check := fun (a b : List Fast.Node) (first : Nat) ↦ do
    unless a.map Fast.writeNode == b.map Fast.writeNode do
      throw (IO.userError s!"WOTS leaf mismatch starting at {first}")
  let checkPaths := fun p seed first count ↦ do
    let expected := one p seed first count
    check expected (four p seed first count) first
    check expected (eight p seed first count) first
    check expected (prepared p seed first count) first
  for count in [:17] do
    checkPaths P S (2 ^ H - count) count
  for size in [95, 96, 97] do
    checkPaths P (List.replicate size 1) 1022 13
  checkPaths (P.drop 1) S 0 8
  for boundary in [256, 65536, 16777216] do
    checkPaths P S (boundary - 4) 9
  let count := 32
  let mut single := #[]
  let mut fourTimes := #[]
  let mut eightTimes := #[]
  let mut preparedTimes := #[]
  for i in [:101] do
    let first := i * count
    let (a, t) ← time fun _ ↦ one P S first count
    let (b, u) ← time fun _ ↦ four P S first count
    let ((c, v), (d, w)) ← timePair i (fun _ ↦ eight P S first count) (fun _ ↦ prepared P S first count)
    check a b first
    check a c first
    check a d first
    if i > 0 then
      single := single.push t
      fourTimes := fourTimes.push u
      eightTimes := eightTimes.push v
      preparedTimes := preparedTimes.push w
  IO.println s!"{count} WOTS leaves: individual {median single} µs, four {median fourTimes} µs, eight {median eightTimes} µs, prepared {median preparedTimes} µs"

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
    ⟨i.toUInt64, (3 * i).toUInt64, (7 * i).toUInt16⟩).toArray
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

/-- Compare the original four-way parent builder with cached and single-use
block construction. Check every retained node and the selected path. -/
private def benchBlock : IO Unit := do
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  for size in [32, 95, 96, 97] do
    let seed := List.replicate size (1 : UInt8)
    let start := 2 ^ 32 - 8
    let src := Fast.LeafBatch.treeSource P seed start
    let batch := (FastKeccak.Tree8.next src).1
    let expected := Fast.LeafBatch.run8 P seed (FastKeccak.Tree8.indices start)
    let encode := fun b ↦ (FastKeccak.Tree8.prepend b []).map Fast.writeNode
    unless encode batch == encode expected do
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

/-- Compare every lane of all ten compression blocks outside the timer. -/
private def compressionWords : Fast.VerifyCompression.Input → List (Vector UInt64 25) × Bytes
  | .inl (a, b, c, d, e, f, g, h, i, j) =>
    ([a, b, c, d, e, f, g, h, i, j].map FastKeccak.unpack, [])
  | .inr v => ([], Fast.writeNode v)

open FastKeccak in
/-- Exercise the eight-way kernel even on portable builds. Mix addresses
across byte boundaries and repeat one index with a different input. -/
private def checkChainStarts (header : Packed) (buf : ByteArray) : IO Unit := do
  let atIndex := fun i j ↦ (Fast.Signature.node buf (i * N), j)
  let xs : Eight Fast.Recover.Input :=
    ⟨⟨atIndex 0 65536, atIndex 1 255, atIndex 2 0, atIndex 3 256⟩,
     ⟨atIndex 4 (2 ^ 32 - 1), atIndex 5 255, atIndex 6 65535, atIndex 7 (2 ^ 24)⟩⟩
  let templates := xs.map fun x ↦ Fast.withHeight header x.2
  for start in [:5] do
    let expected := Chain8.run templates (xs.map Prod.fst) start (3 - start)
    let actual := Fast.Recover.eight header start xs
    unless unpack (Leaf8.packEndpoints actual) == unpack (Leaf8.packEndpoints expected) do
      throw (IO.userError s!"eight-way WOTS mismatch at starting digit {start}")

private def encodeGroups (g : Fast.Recover.Partition Nat) :=
  let enc := fun (xs : List Fast.Recover.Input) ↦ xs.map fun (v, i) ↦ (Fast.writeNode v, i)
  (enc g.zero, enc g.one, enc g.two, g.done.map Fast.writeNode, g.path)

/-- Check each residue modulo eight for all three unfinished chain groups.
Use a nonconstant signature so an ordering error changes the output. -/
private def checkRecovery : IO Unit := do
  let mut state := FastKeccak.pack (Vector.replicate 25 0)
  for _ in [:256] do
    let full := FastKeccak.permute state
    let short := FastKeccak.permuteThree state
    unless FastKeccak.unpack short == FastKeccak.unpack (FastKeccak.firstThree full) do
      throw (IO.userError "terminal Keccak output disagreed")
    let digest := FastKeccak.packedDigest full
    unless (List.range V).map (Fast.digestDigit digest) == Fast.digestDigits digest do
      throw (IO.userError "packed WOTS digit mismatch")
    state := full
  let P := (List.range N).map Nat.toUInt8
  let data := (List.range ((V + H) * N)).map fun i ↦ (i * 73 + i / N).toUInt8
  let buf := data.toByteArray
  checkChainStarts (Fast.verifyHeader P CHAIN (2 ^ H - 1)) buf
  -- Check exact, oversized and truncated WOTS ranges, including an odd
  -- number of complete nodes and an offset beyond machine-word addresses.
  let short := (data.take (V * N + 5)).toByteArray
  for i in [0, 4, 5, 6, 5 + N, short.size, USize.size] do
    for seed in [P, P.drop 1] do
      let d := FastKeccak.packedDigest state
      let (x, p) := Fast.VerifyCompression.recoveredDigest short seed 7 i d
      let (y, q) := Fast.VerifyCompression.recoveredBuffer short seed 7 i (Fast.digestDigits d)
      unless p == q && compressionWords x == compressionWords y do
        throw (IO.userError s!"packed WOTS recovery mismatch at offset {i}")
    for ds in [[], [3], [0, 1, 2, 3, 4], (List.range V).map (· % 4)] do
      let g := Fast.Recover.read (Fast.Signature.pop short) V 0 ds i
      unless encodeGroups (Fast.Signature.readWots short i ds) == encodeGroups g do
        throw (IO.userError s!"WOTS reader mismatch at offset {i}, digit count {ds.length}")
  let check := fun e ds ↦ do
    let expected := Fast.endpoints P e data ds
    let (ends, path) := Fast.endpointsAndPath P e data ds
    let (nodes, offset) := Fast.endpointsAndPathWith (Fast.Signature.pop buf) P e 0 ds
    unless ends.map Fast.writeNode == expected.map Fast.writeNode && path == data.drop (V * N) &&
        nodes.map Fast.writeNode == expected.map Fast.writeNode && offset == V * N do
      throw (IO.userError s!"WOTS recovery mismatch at {e}")
    for seed in [P, P.drop 1] do
      let (input, pos) := Fast.VerifyCompression.recoveredBuffer buf seed e 0 ds
      let reference := Fast.VerifyCompression.prepare seed e
        (Fast.endpointsAndPath seed e data ds).1
      unless pos == offset && compressionWords input == compressionWords reference do
        throw (IO.userError s!"WOTS compression mismatch at {e}")
  for digit in [:3] do
    for count in [:17] do
      let ds := (List.range V).map fun i ↦ if i % 4 == 1 && i / 4 < count then digit else 3
      check (2 ^ H - 1) ds
  for e in [0, 1, 255, 256, 65535, 65536, 2 ^ 31, 2 ^ H - 1] do
    check e ((List.range V).map fun i ↦ (i + e) % 4)
  check 0 []
  check 0 [0, 1, 2, 3, 4]
  for n in [V - 1, V, V + 1, 2 * V] do check 0 ((List.range n).map (· % 5))
  for expected in [0, 1, 7, 8, 9, 2 * N, MSG_LEN, SIG] do
    for size in List.range 10 ++ List.range' (expected - 9) 20 ++ [2 * SIG] do
      let xs := List.replicate size (0 : UInt8)
      unless Fast.hasBytes expected xs == (size == expected) do
        throw (IO.userError s!"size check mismatch at length {size}, expected {expected}")
  for size in [:N + 1] do
    let bytes := data.take size
    let (node, tail) := Fast.popNode bytes
    for offset in [:N] do
      let buf := ((data.take offset) ++ bytes).toByteArray
      unless Fast.writeNode (Fast.Signature.node buf offset) == Fast.writeNode node do
        throw (IO.userError s!"buffer reader mismatch at offset {offset}, length {size}")
    unless Fast.writeNode node == Fast.writeNode (Fast.readChainValue bytes) && tail == bytes.drop N do
      throw (IO.userError s!"node reader mismatch at length {size}")
  let root := Fast.readChainValue data
  let bytes := Fast.writeNode root
  unless Fast.matchesRoot root bytes do throw (IO.userError "root comparison rejected a match")
  for i in [:N] do
    if Fast.matchesRoot root (bytes.modify i (· ^^^ 1)) then
      throw (IO.userError s!"root comparison missed a change at byte {i}")
  let zero : Fast.Node := ⟨0, 0, 0⟩
  for n in [:N + 2] do
    unless Fast.matchesRoot zero (List.replicate n 0) == (n == N) do
      throw (IO.userError s!"root length check failed at {n}")
  let path := data.drop (V * N)
  let siblings := (Fast.readNodes H path).zipIdx
  let header := FastKeccak.singleInit (Fast.treePrefix P).toArray
  let leaf := Fast.readChainValue data
  -- Three siblings fit exactly at offset 5. Exercise both sides of the
  -- range check and offsets outside the addressable buffer.
  let small := (data.take (3 * N + 5)).toByteArray
  for n in [:4] do
    for i in [0, 4, 5, 6, small.size, USize.size] do
      let expected := Fast.climbLoop (Fast.Signature.pop small) header n 3 5 leaf i
      unless Fast.writeNode (Fast.climbBuffer small header n 3 5 leaf i) == Fast.writeNode expected do
        throw (IO.userError s!"buffer path mismatch at offset {i}, length {n}")
  for e in [0, 0x55555555, 0xaaaaaaaa, 2 ^ H - 1] ++ (List.range H).map (2 ^ ·) do
    let expected := siblings.foldl (Fast.climbStep header e) leaf
    unless Fast.climb P leaf e path == Fast.writeNode expected do
      throw (IO.userError s!"authentication path mismatch at {e}")
  IO.println "WOTS recovery, signature reader and authentication path checks passed"

private def checkBatch (xs : List Fast.Verification) (expected : List Bool) : IO Unit := do
  unless Fast.verifyMany xs == expected && xs.map Fast.Verification.verify == expected do
    throw (IO.userError s!"batch verification disagreed for {xs.length} inputs")

private def verificationRows (file : String) : IO (List (Fast.Verification × Bool)) := do
  let mut rows := #[]
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let row ← IO.ofExcept (Json.parse line)
    let request ← IO.ofExcept (row.getObjVal? "request")
    if (← IO.ofExcept (request.getObjValAs? String "op")) != "verify" then continue
    let (pk, e, m, sig) ← IO.ofExcept (verificationInput request)
    let expected ← IO.ofExcept (row.getObjValAs? Bool "expected")
    rows := rows.push ((⟨pk, e, m, sig.toByteArray⟩ : Fast.Verification), expected)
  return rows.toList

private def wotsInputs (file : String) : IO (List (Fast.Verification × Bytes × List Nat)) := do
  let rows ← verificationRows file
  let mut entries := #[]
  for (x, valid) in rows do
    unless valid do continue
    let seed := x.pk.drop N
    let some ds := Fast.checkedDigits seed (x.pk.take N) x.index x.message (x.signature.extract 0 N).data.toList
      | throw (IO.userError "unexpected digit weight")
    entries := entries.push (x, seed, ds)
  if entries.isEmpty then throw (IO.userError "no valid verification inputs")
  return entries.toList

private def comparePair {α β : Type} [BEq β] (label : String) (count : Nat)
    (separate direct : Unit → List α) (encode : α → β) (name := "direct")
    (control := "separate") : IO Unit := do
  let (a, _, oldCount) ← measureBlock separate
  let (b, _, newCount) ← measureBlock direct
  let expected := a.map encode
  unless b.map encode == expected do throw (IO.userError s!"{label} disagreed")
  let mut old := #[]
  let mut new := #[]
  for i in [:201] do
    let ((x, t), (y, u)) ← timePair i separate direct
    unless x.map encode == expected && y.map encode == expected do
      throw (IO.userError s!"{label} changed during timing")
    if i > 0 then
      old := old.push t
      new := new.push u
  let n := count.toFloat
  IO.println s!"{count} signatures, {label} heartbeats: {control} {oldCount}, {name} {newCount}"
  IO.println s!"µs/signature for {label}: {control} {median old / n}, {name} {median new / n}"

/-- Time recovery from the first signature node through the last WOTS endpoint.
Headers and digits are prepared before timing. Both methods return the path offset. -/
private def benchRecovery (file : String) : IO Unit := do
  let inputs := (← wotsInputs file).map fun (x, seed, ds) ↦
    (Fast.verifyHeader seed CHAIN x.index, ds, x.signature)
  let separate := fun _ : Unit ↦ inputs.map fun (header, ds, buf) ↦
    let (vs, offset) := Fast.popNodes (Fast.Signature.pop buf) V N
    (Fast.Recover.endpoints header ds vs, offset)
  let direct := fun _ : Unit ↦ inputs.map fun (header, ds, buf) ↦
    Fast.Recover.readEndpoints (Fast.Signature.pop buf) header V ds N
  comparePair "recovery" inputs.length separate direct fun (ends, offset) ↦
    (ends.map Fast.writeNode, offset)

/-- Use the original reader as a control, including for experiments that
vary only the schedule or compression after reading the signature. -/
private def verifyPerWotsNode (x : Fast.Verification) : Bool :=
  Fast.verifyBufferUsing Fast.VerifyCompression.recovered x.pk x.index x.message x.signature false
    (Fast.checkBuffer x.signature x.index)

/-- Control for the root benchmark and older experiments on split keys. -/
private def verifySplit (x : Fast.Verification) : Bool :=
  Fast.verifyBufferPrepared x.pk x.index x.message x.signature false (Fast.checkBuffer x.signature x.index)

/-- The buffered verifier before sharing the public seed across headers. -/
private def verifySeparate (x : Fast.Verification) : Bool :=
  Fast.verifyPacked x.pk x.index x.message x.signature false (Fast.checkPackedRoot x.signature x.index)

/-- The previous verifier shares the seed only after accepting the weight. -/
private def verifyHeaderOnly (x : Fast.Verification) : Bool :=
  Fast.verifyAfterDigest Fast.popNode Fast.messageDigestRoot x.pk x.index x.message x.signature false
    fun root P d ↦
      if P.length = N then
        let seed := Fast.readVerifySeed P
        let (input, offset) := Fast.VerifyCompression.recoveredWithHeaders x.signature P x.index N d
          (seed.header CHAIN x.index) (seed.header WOTS_PK x.index)
        Fast.checkTree x.signature x.index root (seed.header TREE 0) input offset
      else false

private def benchDigestSeed (file : String) : IO Unit := do
  let rows ← verificationRows file
  for (x, expected) in rows do
    unless verifyHeaderOnly x == expected && x.verify == expected do
      throw (IO.userError s!"seed digest verification disagreed at index {x.index}")
  let valid := (rows.filter Prod.snd).map Prod.fst
  let x :: _ := valid | throw (IO.userError "no valid verification inputs")
  let check := fun (v : Fast.Verification) ↦ do
    let (root, p) := Fast.popNode v.pk
    if h : 18 ≤ v.signature.size then
      let d := Fast.messageDigestSeed (Fast.readPackedSeed p) root v.index v.message v.signature h
      unless d == Fast.messageDigestRoot p root v.index v.message v.signature do
        throw (IO.userError s!"packed seed digest disagreed at index {v.index}")
    else throw (IO.userError "short signature in valid verification inputs")
  for v in valid do check v
  for i in [:2 * N] do check { x with pk := x.pk.modify i (· ^^^ 0xff) }
  for i in [:N] do
    check { x with signature := x.signature.set! i (x.signature[i]! ^^^ 0xff) }
  let changed := valid.map fun v ↦
    { v with signature := v.signature.set! 0 (v.signature[0]! ^^^ 1) }
  let rejected := changed.filter fun v ↦
    let (root, p) := Fast.popNode v.pk
    (Fast.checkWeight (Fast.messageDigestRoot p root v.index v.message v.signature)).isNone
  unless rejected.all (fun v ↦ !verifyHeaderOnly v && !v.verify) do
    throw (IO.userError "wrong digest weight accepted")
  for (label, xs) in [("wrong weight", rejected), ("verification", valid)] do
    if xs.isEmpty then continue
    comparePair label xs.length (fun _ ↦ xs.map verifyHeaderOnly)
      (fun _ ↦ xs.map Fast.Verification.verify) id "shared" "reread"

private def benchSeed (file : String) : IO Unit := do
  let rows ← verificationRows file
  for (x, expected) in rows do
    unless verifySeparate x == expected && verifyHeaderOnly x == expected do
      throw (IO.userError s!"shared seed verification disagreed at index {x.index}")
  let valid := (rows.filter Prod.snd).map Prod.fst
  if valid.isEmpty then throw (IO.userError "no valid verification inputs")
  let inputs := valid.map fun x ↦ (x.pk.drop N, x.index)
  let separate := fun (p, i) ↦
    (Fast.verifyHeader p CHAIN i, Fast.verifyHeader p WOTS_PK i, Fast.verifyHeader p TREE 0)
  let shared := fun (p, i) ↦
    let seed := Fast.readVerifySeed p
    (seed.header CHAIN i, seed.header WOTS_PK i, seed.header TREE 0)
  let encode := fun (a, b, c) ↦ (FastKeccak.unpack a, FastKeccak.unpack b, FastKeccak.unpack c)
  -- Exercise the seed tail and every key-pair index byte even when the
  -- verification fixtures share a public key or use only small indices.
  for j in [:N] do
    let p := (List.replicate N (0 : UInt8)).modify j (fun _ ↦ 0xff)
    for i in [0, 0x01234567, 0x89abcdef, 2 ^ H - 1] do
      unless encode (separate (p, i)) == encode (shared (p, i)) do
        throw (IO.userError s!"header mismatch at seed byte {j}, index {i}")
  comparePair "headers" inputs.length (fun _ ↦ inputs.map separate)
    (fun _ ↦ inputs.map shared) encode "shared" "separate"
  comparePair "verification" valid.length (fun _ ↦ valid.map verifySeparate)
    (fun _ ↦ valid.map verifyHeaderOnly) id "shared" "separate"

private def benchRoot (file : String) : IO Unit := do
  let rows ← verificationRows file
  for (x, expected) in rows do
    unless verifySplit x == expected && verifySeparate x == expected do
      throw (IO.userError s!"packed root verification disagreed at index {x.index}")
  let valid := (rows.filter Prod.snd).map Prod.fst
  let x :: _ := valid | throw (IO.userError "no valid verification inputs")
  let splitDigest := fun (v : Fast.Verification) ↦
    Fast.messageDigestBuffer (v.pk.drop N) (v.pk.take N) v.index v.message v.signature
  let packedDigest := fun (v : Fast.Verification) ↦
    let (root, seed) := Fast.popNode v.pk
    Fast.messageDigestRoot seed root v.index v.message v.signature
  -- Vary both sides of the root/seed boundary, even when the new digest
  -- would reject the signature before reaching the final comparison.
  for i in [:2 * N] do
    let changed := { x with pk := x.pk.modify i (· ^^^ 0xff) }
    unless splitDigest changed == packedDigest changed && verifySplit changed == verifySeparate changed do
      throw (IO.userError s!"public key mismatch at byte {i}")
  comparePair "digest" valid.length (fun _ ↦ valid.map splitDigest)
    (fun _ ↦ valid.map packedDigest) id "packed" "split"
  comparePair "verification" valid.length (fun _ ↦ valid.map verifySplit)
    (fun _ ↦ valid.map verifySeparate) id "packed" "split"

private def verifyDigitList (x : Fast.Verification) : Bool :=
  Fast.verifyBufferUsing (fun _ ↦ Fast.VerifyCompression.recoveredBuffer x.signature)
    x.pk x.index x.message x.signature false (Fast.checkBuffer x.signature x.index)

/-- Start preparation from the digest. Include digit decoding, grouping,
chain recovery and packing, then time the two complete verifiers. -/
private def benchDigits (file : String) : IO Unit := do
  let inputs := (← wotsInputs file).map fun (x, seed, _) ↦
    let d := Fast.messageDigest seed (x.pk.take N) x.index x.message (x.signature.extract 0 N).data.toList
    (x, seed, d)
  let lists := fun _ : Unit ↦ inputs.map fun (x, seed, d) ↦
    Fast.VerifyCompression.recoveredBuffer x.signature seed x.index N (Fast.digestDigits d)
  let packed := fun _ : Unit ↦ inputs.map fun (x, seed, d) ↦
    Fast.VerifyCompression.recoveredDigest x.signature seed x.index N d
  comparePair "preparation" inputs.length lists packed (fun (leaf, offset) ↦
    (compressionWords leaf, offset)) "packed" "list"
  let xs := inputs.map Prod.fst
  unless (xs.map verifyDigitList).all id do throw (IO.userError "valid signature rejected")
  comparePair "verification" xs.length (fun _ ↦ xs.map verifyDigitList)
    (fun _ ↦ xs.map verifySplit) id "packed" "list"

private def benchWots (file : String) : IO Unit := do
  let inputs ← wotsInputs file
  let perNode := fun _ : Unit ↦ inputs.map fun (x, _, ds) ↦
    Fast.Recover.read (Fast.Signature.pop x.signature) V 0 ds N
  let pairs := fun _ : Unit ↦ inputs.map fun (x, _, ds) ↦
    Fast.Signature.readWots x.signature N ds
  comparePair "grouping" inputs.length perNode pairs encodeGroups "pairs" "per-node"
  let xs := inputs.map Prod.fst
  unless (xs.map verifyPerWotsNode).all id do throw (IO.userError "valid signature rejected")
  comparePair "verification" xs.length (fun _ ↦ xs.map verifyPerWotsNode)
    (fun _ ↦ xs.map verifyDigitList) id "pairs" "per-node"

/-- Precompute digits only for the preparation measurement. Full verification
includes all input checks, the message digest and the authentication path. -/
private def benchFusion (file : String) : IO Unit := do
  let inputs ← wotsInputs file
  let separate := fun _ : Unit ↦ inputs.map fun (x, seed, ds) ↦
    let (ends, offset) := Fast.endpointsAndPathWith (Fast.Signature.pop x.signature) seed x.index N ds
    (Fast.VerifyCompression.prepare seed x.index ends, offset)
  let direct := fun _ : Unit ↦ inputs.map fun (x, seed, ds) ↦
    Fast.VerifyCompression.recovered (Fast.Signature.pop x.signature) seed x.index N ds
  comparePair "preparation" inputs.length separate direct fun (leaf, offset) ↦
    (compressionWords leaf, offset)
  let xs := inputs.map Prod.fst
  let previous := fun _ : Unit ↦ xs.map fun x ↦
    Fast.verifyBufferWith x.pk x.index x.message x.signature false
      fun root seed ends offset ↦
        Fast.checkBuffer x.signature x.index root seed (Fast.VerifyCompression.prepare seed x.index ends) offset
  let current := fun _ : Unit ↦ xs.map verifyPerWotsNode
  unless (current ()).all id do throw (IO.userError "valid signature rejected")
  comparePair "verification" xs.length previous current id

/-- Test all residues of the three unfinished groups. Permute the
digits so the chain addresses do not coincide with group positions. -/
private def checkMixed : IO Unit := do
  let seed := (List.range N).map Nat.toUInt8
  let buf := ((List.range (V * N)).map fun i ↦ (i * 73 + i / N).toUInt8).toByteArray
  for i in [:512] do
    let a := 8 + i % 8
    let b := a + 8 + i / 8 % 8
    let c := b + 8 + i / 64
    let ds := (List.range V).map fun j ↦
      let k := (j * 17) % V
      if k < a then 0 else if k < b then 1 else if k < c then 2 else 3
    let pop := Fast.Signature.pop buf
    let (left, p) := Fast.VerifyCompression.recovered pop seed i 0 ds
    let (right, q) := Fast.MixedRecover.recovered pop seed i 0 ds
    unless p == V * N && p == q && compressionWords left == compressionWords right do
      throw (IO.userError s!"mixed WOTS mismatch at {i}")
  IO.println "All 512 WOTS group residues passed"

/-- The first comparison ends before compression. The second runs the
complete buffered verifier on the same inputs, including the path. -/
private def benchMixed (file : String) : IO Unit := do
  for (x, expected) in ← verificationRows file do
    unless Fast.MixedRecover.verify x.pk x.index x.message x.signature == expected do
      throw (IO.userError s!"mixed verification disagreed at index {x.index}")
  let inputs ← wotsInputs file
  let separate := fun _ : Unit ↦ inputs.map fun (x, seed, ds) ↦
    Fast.VerifyCompression.recovered (Fast.Signature.pop x.signature) seed x.index N ds
  let mixed := fun _ : Unit ↦ inputs.map fun (x, seed, ds) ↦
    Fast.MixedRecover.recovered (Fast.Signature.pop x.signature) seed x.index N ds
  comparePair "preparation" inputs.length separate mixed (fun (leaf, offset) ↦
    (compressionWords leaf, offset)) "mixed"
  let xs := inputs.map Prod.fst
  let current := fun _ : Unit ↦ xs.map verifyPerWotsNode
  let trial := fun _ : Unit ↦ xs.map fun x ↦
    Fast.MixedRecover.verify x.pk x.index x.message x.signature
  unless (current ()).all id do throw (IO.userError "valid signature rejected")
  comparePair "verification" xs.length current trial id "mixed"

/-- Control for the final-round comparison. Keep the same packed loop
and reconstruct exactly the same 76-byte block at each level. -/
@[inline] private def fullPath (pop : Nat → Fast.Node × Nat) (header : FastKeccak.Packed)
    (index : Nat) (leaf : Fast.Node) (offset : Nat) : Fast.Node :=
  let initial := { header with a00 := leaf.lo, a01 := leaf.mid, a02 := leaf.hi.toUInt64 }
  Fast.climbPackedUsing FastKeccak.permute pop header H 0 index initial offset

private def verifyFull (x : Fast.Verification) : Bool :=
  let pop := Fast.Signature.pop x.signature
  Fast.verifyBufferPrepared x.pk x.index x.message x.signature false
    fun root seed input offset ↦
      let leaf := Fast.VerifyCompression.digest input
      Fast.matchesRoot (fullPath pop (Fast.verifyHeader seed TREE 0) x.index leaf offset) root

private def verifyPerNode (x : Fast.Verification) : Bool :=
  Fast.verifyBufferPrepared x.pk x.index x.message x.signature false
    (Fast.checkPrepared (Fast.Signature.pop x.signature) x.index)

/-- Isolate loop, final-round or sibling-reader changes on the same buffers.
Use distinct paths and indices and check each result outside the timed region. -/
private def benchPaths (file : String) (finalRound := false) (siblings := false) : IO Unit := do
  let rows ← verificationRows file
  let valid := (rows.filter Prod.snd).map Prod.fst
  if valid.isEmpty then throw (IO.userError "no valid verification inputs")
  let mut inputs := #[]
  for x in valid do
    let some path := Fast.BatchVerify.prepare x | throw (IO.userError "invalid path fixture")
    let leaf := Fast.VerifyCompression.digest path.leaf
    inputs := inputs.push (path, leaf)
  let paths := inputs.toList
  let roots := paths.map fun (p, _) ↦ p.expected
  if siblings then
    let perNode := fun _ : Unit ↦ paths.map fun (p, leaf) ↦
      Fast.climbPath (Fast.Signature.pop p.signature) p.header H 0 p.index leaf p.offset
    let whole := fun _ : Unit ↦ paths.map fun (p, leaf) ↦
      Fast.climbBuffer p.signature p.header H 0 p.index leaf p.offset
    unless (perNode ()).map Fast.writeNode == roots do throw (IO.userError "unexpected root")
    comparePair "path" paths.length perNode whole Fast.writeNode "whole" "per-node"
    unless (valid.map verifyPerNode).all id do throw (IO.userError "valid signature rejected")
    return ← comparePair "verification" valid.length (fun _ ↦ valid.map verifyPerNode)
      (fun _ ↦ valid.map verifySplit) id "whole" "per-node"
  if finalRound then
    let full := fun _ : Unit ↦ paths.map fun (p, leaf) ↦
      fullPath (Fast.Signature.pop p.signature) p.header p.index leaf p.offset
    let short := fun _ : Unit ↦ paths.map fun (p, leaf) ↦
      Fast.climbPath (Fast.Signature.pop p.signature) p.header H 0 p.index leaf p.offset
    unless (full ()).map Fast.writeNode == roots do throw (IO.userError "unexpected root")
    comparePair "path" paths.length full short Fast.writeNode "three" "full"
    unless (valid.map verifyFull).all id do throw (IO.userError "valid signature rejected")
    return ← comparePair "verification" valid.length (fun _ ↦ valid.map verifyFull)
      (fun _ ↦ valid.map verifyPerNode) id "three" "full"
  let run := fun (packed : Bool) ↦ paths.map fun (p, leaf) ↦
    let pop := Fast.Signature.pop p.signature
    if packed then Fast.climbPath pop p.header H 0 p.index leaf p.offset
    else Fast.climbLoop pop p.header H 0 p.index leaf p.offset
  let mut nodes := #[]
  let mut packed := #[]
  for i in [:201] do
    let ((a, t), (b, u)) ← timePair i (fun _ ↦ run false) (fun _ ↦ run true)
    unless a.map Fast.writeNode == roots && b.map Fast.writeNode == roots do
      throw (IO.userError "authentication path disagreed with the public key")
    if i > 0 then
      nodes := nodes.push t
      packed := packed.push u
  let n := paths.length.toFloat
  IO.println s!"{paths.length} paths, µs/path: nodes {median nodes / n}, packed {median packed / n}"

open FastKeccak in
private def wideLoop (count : Nat) (seeds : Eight Nat) : Eight Packed := Id.run do
  let mut w := Eight.interleave (seeds.map (packedLoop 0))
  for _ in [:count] do
    w := Eight.permuteWide w
  return Eight.unpack w

open FastKeccak in
/-- Fixed work for the linker alignment experiment. Compare all lanes
outside the timed region, including the first (warm-up) sample. -/
private def benchAlignment (file : String) : IO Unit := do
  let rows ← verificationRows file
  checkBatch (rows.map Prod.fst) (rows.map Prod.snd)
  let xs := (rows.filter Prod.snd).map Prod.fst
  unless xs.length > 0 && xs.length % 8 == 0 do
    throw (IO.userError "alignment needs a positive multiple of eight valid signatures")
  let expected := List.replicate xs.length true
  let count := 256
  let mut scalar := #[]
  let mut wide := #[]
  let mut buffered := #[]
  let mut batch := #[]
  for i in [:52] do
    let j := i * 8
    let seeds : Eight Nat := ⟨⟨j, j+1, j+2, j+3⟩, ⟨j+4, j+5, j+6, j+7⟩⟩
    let ((a, t), (b, u)) ← timePair i (fun _ ↦ seeds.map (packedLoop count))
      (fun _ ↦ wideLoop count seeds)
    let same := a.zipWith (fun x y ↦ unpack x == unpack y) b
    unless same.lo.a && same.lo.b && same.lo.c && same.lo.d &&
        same.hi.a && same.hi.b && same.hi.c && same.hi.d do
      throw (IO.userError s!"alignment permutation mismatch at sample {i}")
    let ((x, v), (y, w)) ← timePair i (fun _ ↦ xs.map Fast.Verification.verify)
      (fun _ ↦ Fast.verifyMany xs)
    unless x == expected && y == expected do throw (IO.userError "alignment verification mismatch")
    if i > 0 then
      scalar := scalar.push t
      wide := wide.push u
      buffered := buffered.push v
      batch := batch.push w
  let n := (8 * count).toFloat
  let m := xs.length.toFloat
  IO.println s!"µs/permutation: scalar {median scalar / n}, eight-way {median wide / n}"
  IO.println s!"µs/signature: buffered {median buffered / m}, batch {median batch / m}"

private def benchBatch (file : String) : IO Unit := do
  let inputs ← verificationRows file
  checkBatch (inputs.map Prod.fst) (inputs.map Prod.snd)
  let valid := (inputs.filter Prod.snd).map Prod.fst
  if valid.isEmpty then throw (IO.userError "no valid verification inputs")
  -- Repeat small corpora to exercise full groups and every possible tail.
  let pool := (List.replicate 17 valid).flatten
  for n in [:18] do checkBatch (pool.take n) (List.replicate n true)
  let group := pool.take 8
  for i in [:8] do
    let some x := group[i]? | throw (IO.userError "missing batch lane")
    let sig := x.signature
    let last := sig.size - 1
    let bad := sig.set! last (sig[last]! ^^^ 1)
    let expected := (List.replicate 8 true).set i false
    -- A bad sibling reaches the final hash. A bad index is rejected before recovery.
    checkBatch (group.set i { x with signature := bad }) expected
    checkBatch (group.set i { x with index := 2 ^ H }) expected
  let rejected : Fast.Verification := ⟨[], 0, [], ByteArray.empty⟩
  checkBatch (List.replicate 100001 rejected ++ group)
    (List.replicate 100001 false ++ List.replicate 8 true)
  let xs := if valid.length < 8 then group else valid
  let expected := List.replicate xs.length true
  let mut single := #[]
  let mut batch := #[]
  for i in [:201] do
    let ((a, t), (b, u)) ← timePair i (fun _ ↦ xs.map Fast.Verification.verify) (fun _ ↦ Fast.verifyMany xs)
    unless a == expected && b == expected do throw (IO.userError "batch result changed")
    if i > 0 then
      single := single.push t
      batch := batch.push u
  let count := xs.length.toFloat
  IO.println s!"{xs.length} signatures, µs/signature: buffered {median single / count}, batch {median batch / count}"

private def listDigest (P root : Bytes) (e : Nat) (m R : Bytes) : Keccak.Digest256 :=
  FastKeccak.keccak256Short (R ++ (P ++ (root ++ (FRAME ++ (m ++ be 4 e)))))

/-- The previous buffered verifier copied the first 18 bytes before hashing. -/
@[inline] private def copiedDigest (P root : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) :=
  Fast.messageDigest P root e m (sig.extract 0 N).data.toList

private def verifyCopied (x : Fast.Verification) : Bool :=
  Fast.verifyBufferDigestWith copiedDigest (Fast.VerifyCompression.recoveredDigest x.signature)
    x.pk x.index x.message x.signature false (Fast.checkBuffer x.signature x.index)

private def benchRandomizer (file : String) : IO Unit := do
  let rows ← verificationRows file
  for (x, expected) in rows do
    unless verifyCopied x == expected && verifySplit x == expected do
      throw (IO.userError s!"randomizer verification disagreed at index {x.index}")
  let valid := (rows.filter Prod.snd).map Prod.fst
  if valid.isEmpty then throw (IO.userError "no valid verification inputs")
  let inputs := valid.map fun x ↦ (x.pk.drop N, x.pk.take N, x.index, x.message, x.signature)
  let copied := fun _ : Unit ↦ inputs.map fun (p, root, e, m, sig) ↦ copiedDigest p root e m sig
  let direct := fun _ : Unit ↦ inputs.map fun (p, root, e, m, sig) ↦ Fast.messageDigestBuffer p root e m sig
  comparePair "digest" valid.length copied direct id "direct" "copied"
  comparePair "verification" valid.length (fun _ ↦ valid.map verifyCopied)
    (fun _ ↦ valid.map verifySplit) id "direct" "copied"

private def benchDigest (valid : List Fast.Verification) : IO Unit := do
  let bytes := fun n ↦ (List.range n).map fun i ↦ (37 * i + 19).toUInt8
  let check := fun p root e m r ↦ (do
    let packed := Fast.readChainValue root
    unless listDigest p root e m r == Fast.messageDigest p root e m r &&
        listDigest p (Fast.writeNode packed) e m (r.take N) == Fast.messageDigestRoot p packed e m r.toByteArray &&
        listDigest p root e m (r.take N) == Fast.messageDigestBuffer p root e m r.toByteArray do
      throw (IO.userError s!"digest packing disagreed at index {e}") : IO Unit)
  -- Check every randomizer byte and the first WOTS byte against the reference.
  let sample := bytes (N + 1)
  for i in [:N + 1] do
    check (bytes N) (bytes N) 7 (bytes MSG_LEN) (sample.modify i (· ^^^ 0xff))
  -- Vary each byte of the index and check both sides of the layout guard.
  for e in [0, 0x01020304, 0x80000000, 0xffffffff, 2 ^ 32 + 1] do
    for n in [0, N - 1, N, N + 1] do
      check (bytes n) (bytes N) e (bytes MSG_LEN) (bytes N)
      check (bytes N) (bytes n) e (bytes MSG_LEN) (bytes N)
      check (bytes N) (bytes N) e (bytes MSG_LEN) (bytes n)
    for n in [0, MSG_LEN - 1, MSG_LEN + 1, 41, 42, 49, 50] do
      check (bytes N) (bytes N) e (bytes n) (bytes N)
  let inputs := valid.map fun x ↦
    (x.pk.drop N, x.pk.take N, x.index, x.message, (x.signature.extract 0 N).data.toList)
  let run := fun (digest : Bytes → Bytes → Nat → Bytes → Bytes → Keccak.Digest256) ↦
    inputs.map fun (p, root, e, m, r) ↦ digest p root e m r
  let mut list := #[]
  let mut direct := #[]
  for i in [:201] do
    let ((a, t), (b, u)) ← timePair i (fun _ ↦ run listDigest) (fun _ ↦ run Fast.messageDigest)
    unless a == b do throw (IO.userError "message digest disagreed")
    if i > 0 then
      list := list.push t
      direct := direct.push u
  let n := inputs.length.toFloat
  IO.println s!"{inputs.length} messages, µs/digest: list {median list / n}, direct {median direct / n}"

private def benchWeights (file : String) : IO Unit := do
  let rows ← verificationRows file
  let valid := (rows.filter Prod.snd).map Prod.fst
  if valid.isEmpty then throw (IO.userError "no valid verification inputs")
  benchDigest valid
  let check := fun (early : Bool) (x : Fast.Verification) ↦
    let seed := x.pk.drop N
    let root := x.pk.take N
    let r := (x.signature.extract 0 N).data.toList
    if early then Fast.checkedDigits seed root x.index x.message r
    else
      let ds := Fast.digits seed root x.index x.message r
      if ds.sum ≠ T then none else some ds
  let changed := valid.map fun x ↦
    { x with signature := x.signature.set! 0 (x.signature[0]! ^^^ 1) }
  for (name, xs) in [("valid", valid), ("wrong weight", changed.filter fun x ↦ (check false x).isNone)] do
    if xs.isEmpty then continue
    let mut list := #[]
    let mut packed := #[]
    for i in [:201] do
      let ((a, t), (b, u)) ← timePair i (fun _ ↦ xs.map (check false)) (fun _ ↦ xs.map (check true))
      unless a == b do throw (IO.userError "digit checks disagreed")
      if i > 0 then
        list := list.push t
        packed := packed.push u
    let n := xs.length.toFloat
    IO.println s!"{xs.length} {name} digests, µs/digest: list {median list / n}, packed {median packed / n}"

private def sameCache : Fast.PathCache → Fast.PathCache → Bool
  | none, none => true
  | some a, some b => a.path.same b.path && a.root == b.root
  | _, _ => false

private def checkCached (x : Fast.Verification) (expected : Bool) (cache : Fast.PathCache) :
    IO Fast.PathCache := do
  let (ok, next) := Fast.verifyCached x cache
  unless ok == expected && x.verify == expected do
    throw (IO.userError s!"cached verification disagreed at index {x.index}")
  unless (if ok then next.isSome else sameCache next cache) do
    throw (IO.userError "unexpected cache update")
  return next

private def streamChecks (xs : List Fast.Verification) : List Bool := Id.run do
  let mut cache : Fast.PathCache := none
  let mut out := []
  for x in xs do
    let (ok, next) := Fast.verifyCached x cache
    cache := next
    out := ok :: out
  return out.reverse

private def benchCached (file : String) : IO Unit := do
  let rows ← verificationRows file
  let mut cache : Fast.PathCache := none
  for (x, expected) in rows do
    cache ← checkCached x expected cache
  let xs := (rows.filter Prod.snd).map Prod.fst
  let x :: _ := xs | throw (IO.userError "no valid verification inputs")
  let warm ← checkCached x true none
  let again ← checkCached x true warm
  unless sameCache again warm do throw (IO.userError "repeated check changed the cached path")
  let some old := warm | throw (IO.userError "missing verified path")
  let (ok, kept) := Fast.CachedVerify.check old.path (old.root.modify 0 (· ^^^ 1)) warm
  if ok || !(sameCache kept warm) then throw (IO.userError "wrong expected root on cache hit")
  -- Corrupt the randomizer, every WOTS element and every sibling in turn.
  for i in [:1 + V + H] do
    let j := i * N + i % N
    let bad := x.signature.set! j (x.signature[j]! ^^^ 1)
    discard <| checkCached { x with signature := bad } false warm
  discard <| checkCached { x with signature := x.signature.push 0 } false warm
  discard <| checkCached { x with index := 2 ^ H } false warm
  discard <| checkCached { x with message := [] } false warm
  discard <| checkCached { x with pk := [] } false warm
  discard <| checkCached { x with index := x.index ^^^ 1 } false warm
  discard <| checkCached { x with message := x.message.modify 0 (· ^^^ 1) } false warm
  for i in [0, N] do
    discard <| checkCached { x with pk := x.pk.modify i (· ^^^ 1) } false warm
  -- Count identical paths outside the timed region, for accepted inputs only.
  cache := none
  let mut hits := 0
  for v in xs do
    let next ← checkCached v true cache
    if sameCache next cache then hits := hits + 1
    cache := next
  let expected := List.replicate xs.length true
  let methods : Array (List Fast.Verification → List Bool) :=
    #[List.map Fast.Verification.verify, List.map (fun v ↦ (Fast.verifyCached v none).1), streamChecks]
  let mut samples : Array (Array Nat) := #[#[], #[], #[]]
  for i in [:202] do
    for k in [:3] do
      let j := (i + k) % 3
      let some run := methods[j]? | throw (IO.userError "missing method")
      let (ys, elapsed) ← time fun _ ↦ run xs
      unless ys == expected do throw (IO.userError "cached result changed")
      if i > 0 then samples := samples.modify j (·.push elapsed)
  let us := samples.map fun a ↦ median a / xs.length.toFloat
  IO.println s!"{xs.length} signatures, {hits} hits, µs/signature: buffered {us[0]!}, cold {us[1]!}, stream {us[2]!}"

def main (args : List String) : IO Unit := do
  if let ["--siblings", file] := args then return ← benchPaths file false true
  if let ["--final", file] := args then return ← benchPaths file true
  if let ["--paths", file] := args then return ← benchPaths file
  if let ["--weights", file] := args then return ← benchWeights file
  if let ["--cached", file] := args then return ← benchCached file
  if let ["--alignment", file] := args then return ← benchAlignment file
  if let ["--batch", file] := args then return ← benchBatch file
  if args == ["--mixed"] then return ← checkMixed
  if let ["--mixed", file] := args then return ← benchMixed file
  if let ["--digest-seed", file] := args then return ← benchDigestSeed file
  if let ["--seed", file] := args then return ← benchSeed file
  if let ["--root", file] := args then return ← benchRoot file
  if let ["--randomizer", file] := args then return ← benchRandomizer file
  if let ["--digits", file] := args then return ← benchDigits file
  if let ["--wots", file] := args then return ← benchWots file
  if let ["--fused", file] := args then return ← benchFusion file
  if let ["--recovery", file] := args then return ← benchRecovery file
  if args == ["--recovery"] then return ← checkRecovery
  if args == ["--chains"] then return ← benchChains
  if args == ["--leaves"] then return ← benchLeaves
  if args == ["--block"] then return ← benchBlock
  if args == ["--parents"] then return ← benchParents
  let (file, check) ← match args with
    | [file] => pure (file, false)
    | [file, "--check"] => pure (file, true)
    | _ => throw (IO.userError "expected --alignment FILE, --digest-seed FILE, --seed FILE, --root FILE, --randomizer FILE, --digits FILE, --wots FILE, --paths FILE, --siblings FILE, --final FILE, --weights FILE, --cached FILE, --batch FILE, --recovery [FILE], --fused FILE, --mixed [FILE], --chains, --leaves, --parents, --block or the verification corpus path and optional --check")
  let count := 65536
  let mut samples := #[]
  let mut lane : UInt64 := 0
  for seed in [:6] do
    let (state, elapsed) ← time fun _ ↦ packedLoop count seed
    lane := lane ^^^ state.a00
    if seed > 0 then samples := samples.push elapsed
  let permutation := median samples / count.toFloat
  -- A valid signature uses one digest, 69 chain steps, ten compression blocks, and 32 parents.
  let baseline := 112 * permutation
  IO.println s!"packed Keccak-f: {permutation} µs per permutation (lane checksum {lane})"
  IO.println s!"112-permutation scalar baseline: {baseline} µs, regression budget: {regressionMultiplier * baseline} µs"
  let data ← IO.FS.readFile file
  let mut valid := 0
  let mut withinBudget := true
  for line in data.splitOn "\n" do
    if line.isEmpty then continue
    if let some ok ← bench line baseline then
      valid := valid + 1
      withinBudget := withinBudget && ok
  unless valid > 0 do throw (IO.userError "verification corpus had no valid signatures")
  if check && !withinBudget then
    throw (IO.userError s!"fast verification exceeded {regressionMultiplier}× the scalar baseline")
