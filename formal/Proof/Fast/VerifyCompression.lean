module

public import Fast.VerifyCompression
public import Proof.Fast.Compression

@[expose] public section

namespace leanXMSS.Fast.VerifyCompression

open Spec FastKeccak

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem digest_eq (header : Bytes) (nodes : List Node) :
    digest header nodes = Compression.digest header nodes := by
  unfold digest
  split
  · rename_i h
    split
    · rw [Compression.digest, ite_eq_left ⟨h, by simp only [List.length_cons, List.length_nil]⟩]
      rfl
    · rfl
  · rfl

theorem leaf_eq (P : Bytes) (e : Nat) (nodes : List Node) :
    leaf P e nodes = compress P e nodes := by
  unfold leaf compress
  rw [digest_eq]

end leanXMSS.Fast.VerifyCompression
