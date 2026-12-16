module

public import Fast.LeafSource
public import Proof.Fast.LeafBatch
public import Proof.Fast.Chains3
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

private theorem chain_eq (P : Bytes) (hp : P.length = N) :
    withLeaf (chainHeader P 0) = chainHeader P := by
  funext i
  let head := P ++ be 1 0 ++ be 8 0 ++ be 1 CHAIN
  have hh : head.length = 28 := by simp [head, be_length, hp, N]
  simpa only [chainHeader, chainHead, head, be4_bytes, indexBytes] using
    withLeaf_singleInit head hh i

private theorem pk_eq (P : Bytes) (hp : P.length = N) :
    withLeaf (readHeader (P ++ adrs WOTS_PK 0)) =
      fun i ↦ readHeader (P ++ adrs WOTS_PK i) := by
  funext i
  let head := P ++ be 1 0 ++ be 8 0 ++ be 1 WOTS_PK
  have hh : head.length = 28 := by simp [head, be_length, hp, N]
  simpa only [head, adrs, List.append_assoc, be4_bytes, indexBytes] using
    withLeaf_readHeader head (be 4 0 ++ be 4 0) hh i

theorem leafBlocks3_eq (chain pk : Nat → Packed) :
    leafBlocks3 chain pk = leafBlocksWith chain pk := by
  funext leaf states
  rw [leafBlocks3, Chains3.endpoints_eq]
  rfl

attribute [local irreducible] compress8 squeeze8 withLeaf shakeBlock readHeader chainHeader in
theorem withBatch_eq {α : Type} (P S : Bytes)
    (use : (Eight Nat → Eight Node) → α) :
    withBatch P S use = use (run8 P S) := by
  unfold withBatch
  split
  · rename_i h
    obtain ⟨hp, hs⟩ := h
    apply congrArg use
    funext leaves
    have short (j : Nat) : (P ++ adrs WOTS_PRF j ++ S).length < Keccak.rate := by
      simpa only [adrs, List.length_append, be_length, hp, N] using hs
    unfold run8 packedBatch
    simp only [Eight.map, Four.map, shortInputs, short, hp, and_self, ↓reduceIte,
      prf_eq P S _ hp, chain_eq P hp, pk_eq P hp, leafBlocks3_eq, leafBlocks]
  · rfl

theorem treeSource_eq (P S : Bytes) (first : Nat) :
    treeSource P S first =
      Tree8.Source.leaves (fun i ↦ run8 P S (Tree8.indices i)) first := by
  rw [treeSource, withBatch_eq]

theorem generateTree_eq (P S : Bytes) (first count : Nat) :
    generateTree P S first count = generate P S first count := by
  rw [generateTree, withBatch_eq, mapBatches_eq _ _ _ (run8_eq P S)
    (generate8_eq P S), generate, generate8_eq]

end leanXMSS.Fast.LeafBatch
