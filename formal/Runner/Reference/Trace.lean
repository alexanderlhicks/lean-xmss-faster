import Runner.Protocol

namespace leanXMSS.Runner.Reference

open Lean Spec

private structure Trace where
  hashes : Nat := 0
  lastInput : Bytes := []

private def traceKeccak (input : Bytes) : StateM Trace Bytes := do
  modify fun trace ↦ ⟨trace.hashes + 1, input⟩
  return Ref.keccak Keccak.keccakF1600 input

/-- Prechecks do no hashing. A bad digit sum stops after the digest. A root mismatch reaches
the parent at height `H`. The classifier uses the execution trace and the public inputs. -/
private def rejection (pk m sig : Bytes) (valid : Bool) (trace : Trace) : String :=
  let e := toNat (sig.take 4)
  if valid then "accept"
  else if pk.length ≠ 2 * N then "pkLength"
  else if m.length ≠ MSG_LEN then "messageLength"
  else if sig.length ≠ SIG then "signatureLength"
  else if trace.hashes == 1 &&
      trace.lastInput == Gen.digestInput (pk.take N) (pk.drop N) e m ((sig.drop 4).take N) then "digits"
  else if trace.hashes > 1 && trace.lastInput.length == 3 * N + 22 &&
      trace.lastInput.take (N + 22) == pk.take N ++ adrs TREE 0 H 0 then "root"
  else "unclassified"

def verifyTrace (pk m sig : Bytes) : Json :=
  let (valid, trace) := (Gen.verify traceKeccak pk m sig).run {}
  Json.mkObj [("valid", toJson valid), ("branch", toJson (rejection pk m sig valid trace)),
    ("hashes", toJson trace.hashes)]

end leanXMSS.Runner.Reference
