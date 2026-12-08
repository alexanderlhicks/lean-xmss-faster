module

public import Proof.Security.Bridge.Honest

section

@[expose] public section

/-!
# What the prepared cache resolves

Every chain prefix, leaf and in-range node resolves in the prepared cache to the value the model's
secret key stores.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

theorem chainWalk_split (parameter : PublicParameter) (index : LeafIndex) (chain : ChainIndex)
    (start s1 s2 : Nat) (value : Digest) :
    (Concrete.chainWalk parameter index chain start (s1 + s2) value : OracleComp HashSpec Digest) =
      Concrete.chainWalk parameter index chain start s1 value >>=
        Concrete.chainWalk parameter index chain (start + s1) s2 := by
  induction s2 with
  | zero => simp [Concrete.chainWalk]
  | succ s2 ih =>
      rw [show s1 + (s2 + 1) = s1 + s2 + 1 from rfl, Concrete.chainWalk, ih, bind_assoc]
      apply bind_congr
      intro x
      rw [Concrete.chainWalk]
      simp only [Nat.add_assoc]

/-- The computation resolves to some value. -/
def Res {α : Type} (cache : QueryCache HashSpec) (c : OracleComp HashSpec α) : Prop :=
  ∃ v, Resolves cache c v

theorem Res.of_bind {α β : Type} {cache : QueryCache HashSpec} {c : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β} (h : Res cache (c >>= f)) : Res cache c := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha, -⟩ := hv.of_bind
  exact ⟨a, ha⟩

theorem treeNode_children {cache : QueryCache HashSpec} {parameter : PublicParameter}
    {secret : LeafIndex → ChainIndex → Digest} {levels : Nat} {node : MerkleNode}
    (h : Res cache (Concrete.treeNode parameter secret (levels + 1) node : OracleComp HashSpec Digest))
    (right : Bool) :
    Res cache (Concrete.treeNode parameter secret levels (Concrete.childNode node right) :
      OracleComp HashSpec Digest) := by
  obtain ⟨v, hv⟩ := h
  rw [Concrete.treeNode_succ_eq] at hv
  obtain ⟨left, hleft, hv⟩ := hv.of_bind
  obtain ⟨rightValue, hright, -⟩ := hv.of_bind
  cases right
  · exact ⟨left, hleft⟩
  · exact ⟨rightValue, hright⟩

theorem merkleNodeOfNat_child (j : Nat) :
    Concrete.merkleNodeOfNat j = Concrete.childNode (Concrete.merkleNodeOfNat (j / 2)) (j % 2 == 1) := by
  apply Fin.ext
  simp only [Concrete.merkleNodeOfNat, Concrete.childNode, lifetime, treeHeight]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : Digest × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem tree_res (h : Prepared seed d result cache) (m : Nat) (hm : m ≤ 32) (j : Nat)
    (hj : j < 2 ^ m) :
    Res cache (Concrete.treeNode d.parameter d.secret (32 - m) (Concrete.merkleNodeOfNat j) :
      OracleComp HashSpec Digest) := by
  induction m generalizing j with
  | zero =>
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      exact ⟨_, h.resolves⟩
  | succ m ih =>
      have hparent := ih (by omega) (j / 2) (Nat.div_lt_of_lt_mul (by
        rw [pow_succ] at hj
        omega))
      rw [show 32 - m = 32 - (m + 1) + 1 by omega] at hparent
      rw [merkleNodeOfNat_child j]
      exact treeNode_children hparent _

/-! ## Values -/

theorem tree (h : Prepared seed d result cache) (level : Nat) (hlevel : level ≤ 32) (j : Nat)
    (hj : j < 2 ^ (32 - level)) :
    Resolves cache (Concrete.treeNode d.parameter d.secret level (Concrete.merkleNodeOfNat j))
      ((modelSecretKey d result).treeValue ⟨level, by simp [treeHeight]; omega⟩ (Concrete.merkleNodeOfNat j)) := by
  have hres := h.tree_res (32 - level) (by omega) j hj
  rw [show 32 - (32 - level) = level by omega] at hres
  obtain ⟨v, hv⟩ := hres
  have hval := h.replay_eq (treeNode_tweakable _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  rw [hval]
  exact hv

theorem chain (h : Prepared seed d result cache) (index : LeafIndex) (chain : ChainIndex) (digit : Digit) :
    Resolves cache (Concrete.chainWalk d.parameter index chain 0 digit.val (d.secret index chain))
      ((modelSecretKey d result).chainValue index chain digit) := by
  have hleaf := h.tree 0 (by omega) index.val (lt_of_lt_of_eq index.isLt (by norm_num [lifetime, treeHeight]))
  have hnode : Concrete.merkleNodeOfNat index.val = index := by
    apply Fin.ext
    simp [Concrete.merkleNodeOfNat, Nat.mod_eq_of_lt index.isLt]
  rw [hnode, Concrete.treeNode_zero_eq] at hleaf
  obtain ⟨endpoints, hendpoints, -⟩ := hleaf.of_bind
  have hfull := hendpoints.of_sequenceFin chain
  have hsplit := chainWalk_split d.parameter index chain 0 digit.val (chainLength - 1 - digit.val)
    (d.secret index chain)
  have hd : digit.val + (chainLength - 1 - digit.val) = chainLength - 1 := by
    have := digit.isLt
    simp only [chainLength, winternitzBits] at this ⊢
    omega
  rw [hd] at hsplit
  rw [hsplit] at hfull
  obtain ⟨v, hv, -⟩ := hfull.of_bind
  have hval := h.replay_eq (chainWalk_tweakable _ _ _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  rw [hval]
  exact hv

theorem rootValue (h : Prepared seed d result cache) :
    (modelSecretKey d result).treeValue ⟨32, by simp [treeHeight]⟩ Concrete.rootNode = result.1 := by
  have hv : Resolves cache (Concrete.treeNode d.parameter d.secret 32 Concrete.rootNode) result.1 :=
    h.resolves
  have hval := h.replay_eq (treeNode_tweakable _ _ _ _) hv
  simp only [modelSecretKey, Concrete.precomputedSecretKey]
  exact hval

end Prepared

end leanXmss.Security.Bridge
end

end
