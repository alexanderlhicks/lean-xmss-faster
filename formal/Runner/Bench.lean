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
    let (ends, c) ← time fun _ ↦ Fast.endpointBytes P e ((sig.drop N).take (V * N)) ds
    let (leaf, w) ← time fun _ ↦ Fast.leafFromBytes P e ends
    let (top, a) ← time fun _ ↦
      Fast.climb P leaf e (chunks (sig.drop (N + V * N)) N)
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

def main (args : List String) : IO Unit := do
  let (file, check) ← match args with
    | [file] => pure (file, false)
    | [file, "--check"] => pure (file, true)
    | _ => throw (IO.userError "expected the verification corpus path and optional --check")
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
