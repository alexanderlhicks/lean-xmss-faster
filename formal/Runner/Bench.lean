import Runner.Protocol
import Fast.Driver

open Lean leanXMSS leanXMSS.Spec leanXMSS.Runner

private def median (samples : Array Nat) : Float :=
  (samples.qsort (· < ·))[samples.size / 2]!.toFloat / 1000

private def time {α : Type} (action : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let result := action ()
  let finish ← IO.monoNanosNow
  return (result, finish - start)

private def packedLoop (count : Nat) : FastKeccak.Packed := Id.run do
  let mut state := FastKeccak.pack (Vector.replicate 25 0)
  for _ in [:count] do
    state := FastKeccak.permute state
  return state

private def bench (line : String) : IO Unit := do
  let parsed : Except String (Bytes × Nat × Bytes × Bytes) := do
    let row ← Json.parse line
    let request ← row.getObjVal? "request"
    let accepted ← row.getObjValAs? Bool "expected"
    unless accepted do throw "skip"
    verificationInput request
  let .ok (pk, e, m, sig) := parsed | return ()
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
    let (ends, c) ← time fun _ ↦ Fast.endpoints P e ((sig.drop N).take (V * N)) ds
    let (leaf, w) ← time fun _ ↦ Fast.leaf P e ends
    let (top, a) ← time fun _ ↦
      Fast.climb P leaf e (chunks (sig.drop (N + V * N)) N)
    unless top == root && ds.sum == T do throw (IO.userError "phase result disagreed")
    if i > 0 then
      total := total.push wall
      digest := digest.push d
      chains := chains.push c
      compress := compress.push w
      climb := climb.push a
  IO.println s!"index {e}: reference {median reference} µs, fast {median total} µs, digest {median digest} µs, chains {median chains} µs, compression {median compress} µs, path {median climb} µs"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the verification corpus path")
  let count := 65536
  let (state, elapsed) ← time fun _ ↦ packedLoop count
  IO.println s!"packed Keccak-f: {elapsed.toFloat / count.toFloat / 1000} µs per permutation (lane 0: {state.a00})"
  let data ← IO.FS.readFile file
  for line in data.splitOn "\n" do
    unless line.isEmpty do bench line
