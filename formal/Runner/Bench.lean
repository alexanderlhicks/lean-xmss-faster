import Runner.Protocol
import Fast.Driver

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
    if !(← row.getObjValAs? Bool "expected") then return none
    return some (← verificationInput request)
  let .ok inputs := parsed | throw (IO.userError "invalid benchmark corpus row")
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
    let (ds, d) ← time fun _ ↦ Fast.digits P root e m (sig.take N)
    let (ends, c) ← time fun _ ↦ Fast.endpoints P e (sig.drop N) ds
    let (leaf, w) ← time fun _ ↦ Fast.compress P e ends
    let (top, a) ← time fun _ ↦
      Fast.climb P leaf e (sig.drop (N + V * N))
    unless top == root && ds.sum == T do throw (IO.userError "phase result disagreed")
    if i > 0 then
      total := total.push wall
      digest := digest.push d
      chains := chains.push c
      compress := compress.push w
      climb := climb.push a
  let fast := median total
  IO.println s!"index {e}: reference {median reference} µs, fast {fast} µs ({fast / baseline}× scalar baseline)"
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

/-- The single-leaf control already uses four-way chains. Compare the entire
ordered list, including tails and SHAKE inputs on either side of one rate block. -/
private def benchLeaves : IO Unit := do
  let P := (List.range N).map Nat.toUInt8
  let S := (List.range 32).map Nat.toUInt8
  let one := fun p s first count ↦ (List.range count).map fun i ↦ Fast.wotsPkNode p s (first + i)
  let four := fun p s first count ↦ FastKeccak.mapInFours (Fast.wotsPkNode p s)
    (Fast.LeafBatch.run p s) (List.range' first count)
  let eight := Fast.LeafBatch.generate
  let check := fun (a b : List Fast.Node) (first : Nat) ↦ do
    unless a.map Fast.writeNode == b.map Fast.writeNode do
      throw (IO.userError s!"WOTS leaf mismatch starting at {first}")
  let checkPaths := fun p seed first count ↦ do
    let expected := one p seed first count
    check expected (four p seed first count) first
    check expected (eight p seed first count) first
  for count in [:17] do
    checkPaths P S (2 ^ H - count) count
  for size in [95, 96, 97] do
    checkPaths P (List.replicate size 1) 1022 13
  checkPaths (P.drop 1) S 0 8
  let count := 32
  let mut single := #[]
  let mut fourTimes := #[]
  let mut eightTimes := #[]
  for i in [:101] do
    let first := i * count
    let (a, t) ← time fun _ ↦ one P S first count
    let ((b, u), (c, v)) ← timePair i (fun _ ↦ four P S first count) (fun _ ↦ eight P S first count)
    check a b first
    check a c first
    if i > 0 then
      single := single.push t
      fourTimes := fourTimes.push u
      eightTimes := eightTimes.push v
  IO.println s!"{count} WOTS leaves: individual {median single} µs, four {median fourTimes} µs, eight {median eightTimes} µs"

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

def main (args : List String) : IO Unit := do
  if args == ["--leaves"] then return ← benchLeaves
  if args == ["--parents"] then return ← benchParents
  let (file, check) ← match args with
    | [file] => pure (file, false)
    | [file, "--check"] => pure (file, true)
    | _ => throw (IO.userError "expected --leaves, --parents or the verification corpus path and optional --check")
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
