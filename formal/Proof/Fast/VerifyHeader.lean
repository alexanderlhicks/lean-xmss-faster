module

public import Fast.VerifyHeader
public import Proof.Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

set_option maxRecDepth 4096 in
theorem verifyHeader_eq (P : Bytes) (kind keypair : Nat) :
    verifyHeader P kind keypair = singleInit (headerPrefix P kind keypair).toArray := by
  unfold verifyHeader
  split
  · have one : be 1 kind = [kind.toUInt8] := by
      change [(kind / 1).toUInt8] = _
      rw [Nat.div_one]
    rw [headerPrefix, one, be4_bytes, show be 1 0 = [0] from rfl,
      show be 8 0 = [0,0,0,0,0,0,0,0] from rfl]
    rw [← show ∀ xs, (popRate xs).1 = singleInit xs.toArray from
      fun xs ↦ congrArg Prod.fst (popRate_eq xs)]
    simp only [List.cons_append, List.nil_append, popRate, popWord, headerWord]
    simp [readWord, byte_list]
  · rfl

end leanXMSS.Fast
