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
private def rejection (pk : Bytes) (e : Nat) (m sig : Bytes) (valid : Bool) (trace : Trace) : String :=
  if valid then "accept"
  else if pk.length ≠ 2 * N then "pkLength"
  else if 2 ^ H ≤ e then "index"
  else if m.length ≠ MSG_LEN then "messageLength"
  else if sig.length ≠ SIG then "signatureLength"
  else if trace.hashes == 1 &&
      trace.lastInput == Gen.digestInput (pk.drop N) (pk.take N) e m (sig.take N) then "digits"
  else if trace.hashes > 1 && trace.lastInput.length == 3 * N + 22 &&
      trace.lastInput.take (N + 22) == pk.drop N ++ adrs TREE 0 H 0 then "root"
  else "unclassified"

def verifyTrace (pk : Bytes) (e : Nat) (m sig : Bytes) : Json :=
  let (valid, trace) := (Gen.verify traceKeccak pk e m sig).run {}
  Json.mkObj [("valid", toJson valid), ("branch", toJson (rejection pk e m sig valid trace)),
    ("hashes", toJson trace.hashes)]

end leanXMSS.Runner.Reference
