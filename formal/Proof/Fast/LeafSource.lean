module

public import Fast.LeafSource
public import Proof.Fast.LeafBatch
public import HashSigTools.Proof.LeafInput

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

private theorem prf_eq (P S : Bytes) (i : Nat) (hp : P.length = N) :
    withLeaf (shakeBlock (P ++ adrs WOTS_PRF 0 ++ S)) i =
      shakeBlock (P ++ adrs WOTS_PRF i ++ S) := by
  let head := P ++ be 1 0 ++ be 8 0 ++ be 1 WOTS_PRF
  have hh : head.length = 28 := by simp [head, be_length, hp, N]
  have h := withLeaf_shakeBlock head (be 4 0 ++ be 4 0 ++ S) hh i
  simp only [head, adrs, List.append_assoc, be4_bytes, indexBytes] at h ⊢
  exact h

attribute [local irreducible] compress8 squeeze8 withLeaf shakeBlock in
theorem treeSource_eq (P S : Bytes) (first : Nat) :
    treeSource P S first =
      Tree8.Source.leaves (fun i ↦ run8 P S (Tree8.indices i)) first := by
  unfold treeSource
  split
  · rename_i h
    obtain ⟨hp, hs⟩ := h
    apply congrArg (fun f ↦ Tree8.Source.leaves f first)
    funext i
    have short (j : Nat) : (P ++ adrs WOTS_PRF j ++ S).length < Keccak.rate := by
      simpa only [adrs, List.length_append, be_length, hp, N] using hs
    unfold run8
    simp only [Eight.map, Four.map, shortInputs, short, hp, and_self, ↓reduceIte,
      prf_eq P S _ hp]
  · rfl

end leanXMSS.Fast.LeafBatch
