module

public import Fast.VerifyCompression
public import Proof.Fast.LeafBatch
public import Proof.Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast.VerifyCompression

open Spec FastKeccak FastKeccak.Leaf8

private theorem group (n : Nat) (xs : List Node) (h : xs.length = n + 8) :
    ∃ (g : Eight Node) (rest : List Node),
      xs = Chain8.prepend g.lo (Chain8.prepend g.hi rest) ∧ rest.length = n := by
  iterate 8
    cases xs
    · simp at h
    rename_i xs
  rename_i a b c d e f g i
  exact ⟨⟨⟨a, b, c, d⟩, ⟨e, f, g, i⟩⟩, xs, rfl, by simpa using h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem digest_prepare (P : Bytes) (index : Nat) (ends : List Node) :
    digest (prepare P index ends) = compress P index ends := by
  unfold prepare
  split
  · rename_i h
    obtain ⟨hp, hn⟩ := h
    have hh : (P ++ adrs WOTS_PK index).length = 40 := by simp [hp, adrs, be_length, N]
    rw [verifyHeader_pk P WOTS_PK index hp]
    unfold compress Compression.digest
    rw [ite_eq_left ⟨hh, by rw [hn]⟩]
    obtain ⟨a, r, rfl, ha⟩ := group 64 ends hn
    obtain ⟨b, r, rfl, hb⟩ := group 56 r ha
    obtain ⟨c, r, rfl, hc⟩ := group 48 r hb
    obtain ⟨d, r, rfl, hd⟩ := group 40 r hc
    obtain ⟨e, r, rfl, he⟩ := group 32 r hd
    obtain ⟨f, r, rfl, hf⟩ := group 24 r he
    obtain ⟨g, r, rfl, hg⟩ := group 16 r hf
    obtain ⟨i, r, rfl, hi⟩ := group 8 r hg
    obtain ⟨j, r, rfl, hj⟩ := group 0 r hi
    rw [List.eq_nil_of_length_eq_zero hj]
    rfl
  · rfl

set_option maxRecDepth 8192 in
theorem digest8_eq (xs : Eight Input) : digest8 xs = xs.map digest := by
  unfold digest8
  split
  · rw [compress8_eq]
    rfl
  · rfl

end leanXMSS.Fast.VerifyCompression
