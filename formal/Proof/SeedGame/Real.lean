module

public import Proof.Reduction.RequestSampling

section

@[expose] public section

/-!
# The real scheme's honest computations

In the model's oracle (`tagHash`), with every derivation programmed, a real tree node is the model's
node with the derivation queries erased, and the real key generation resolves to the model's key
(`Prepared.realKeygen`).
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-- The real key generation from the seed `S`, in the model's oracle. -/
noncomputable def realKeygen (seed : MasterSeed) :
    OracleComp HashSpec (leanXmss.HashSig.PublicKey × leanXmss.Generic.SecretKey) :=
  simulateQ tagHash (leanXmss.Generic.KeyGenerationAndSigning.keygenFromSeedWithHash
    (m := OracleComp leanXmss.Generic.SchemeHashSpec) seed)

/-- Key generation queries the keys' derivation, reads `P` and `SK.prf`, and builds the tree. -/
theorem realKeygen_eq (seed : MasterSeed) :
    realKeygen seed = (do
      let param ← (Concrete.oracleHash (keysInput seed) : OracleComp HashSpec HashOutput)
      let root ← simulateQ tagHash (leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash
        (m := OracleComp leanXmss.Generic.SchemeHashSpec) (keysParameter param) seed
          leanXmss.Generic.logLifetime 0)
      return ((⟨root, keysParameter param⟩ : leanXmss.HashSig.PublicKey),
        (⟨seed, keysParameter param, keysPrf param, root⟩ : leanXmss.Generic.SecretKey))) := by
  simp only [realKeygen, leanXmss.Generic.KeyGenerationAndSigning.keygenFromSeedWithHash,
    leanXmss.Generic.KeyGenerationAndSigning.deriveKeysWithHash, simulateQ_bind, simulateQ_pure,
    tag_xof, bind_map_left, bind_assoc, pure_bind, keyParameter_keys, keyPrf_keys]
  rfl

/-! ## Erasing the derivations -/

theorem otsSecrets_resolves (seed : MasterSeed) (d : Derivations) (index : LeafIndex) :
    Resolves (progCache seed d) (simulateQ tagHash
      (leanXmss.Generic.KeyGenerationAndSigning.otsSecretsWithHash
        (m := OracleComp leanXmss.Generic.SchemeHashSpec) d.parameter index seed))
      (d.secret index) := by
  unfold leanXmss.Generic.KeyGenerationAndSigning.otsSecretsWithHash
  simp only [simulateQ_bind, simulateQ_pure, tag_xof, bind_map_left]
  change Resolves _ (liftM (HashSpec.query (otsInput d.parameter seed index)) >>= fun output =>
    (pure _ : OracleComp HashSpec _)) _
  exact .query _ _ (progCache_ots seed d index) _ _ (.pure _)

theorem leafKey_eq (j : Nat) :
    (⟨j % leanXmss.Generic.lifetime, Nat.mod_lt _ (by decide)⟩ : leanXmss.Generic.LeafIndex) = Concrete.merkleNodeOfNat j :=
  rfl

/-- A real node is the model's with its derivations erased. -/
theorem erases_treeNode (seed : MasterSeed) (d : Derivations) (level : Nat) (hlevel : level ≤ 32)
    (j : Nat) (hj : j < 2 ^ (32 - level)) :
    Erases (progCache seed d) (simulateQ tagHash
        (leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash
          (m := OracleComp leanXmss.Generic.SchemeHashSpec) d.parameter seed level j))
      (Concrete.treeNode d.parameter d.secret level (Concrete.merkleNodeOfNat j)) := by
  induction level generalizing j with
  | zero =>
      rw [leanXmss.Generic.KeyGenerationAndSigning.treeNode_eq_zero, Concrete.treeNode_zero_eq,
          leafKey_eq j]
      unfold leanXmss.Generic.KeyGenerationAndSigning.oneTimePublicKeyWithHash Concrete.leafAt
          Concrete.oneTimePublicKey
      simp only [simulateQ_bind, bind_assoc]
      apply (erases_pure_of_resolves (otsSecrets_resolves seed d _)).bind_known
      simp only [tag_sequenceFin, tag_chainWalk, tag_leafHash]
      exact .refl _ _
  | succ level ih =>
      rw [leanXmss.Generic.KeyGenerationAndSigning.treeNode_eq_succ, Concrete.treeNode_succ_eq]
      simp only [simulateQ_bind, dite_eq_left (show level < treeHeight by simp only [treeHeight]; omega)]
      have hj2 : 2 * j + 1 < 2 ^ (32 - level) := by
        rw [show 32 - level = 32 - (level + 1) + 1 by omega, pow_succ]
        omega
      have hjlt : j < 4294967296 := by
        have := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (show 32 - (level + 1) ≤ 32 by omega))
        simpa using this
      have hleft : Concrete.childNode (Concrete.merkleNodeOfNat j) false = Concrete.merkleNodeOfNat (2 * j) := by
        apply Fin.ext
        simp [Concrete.childNode, Concrete.merkleNodeOfNat, lifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      have hright : Concrete.childNode (Concrete.merkleNodeOfNat j) true =
          Concrete.merkleNodeOfNat (2 * j + 1) := by
        apply Fin.ext
        simp [Concrete.childNode, Concrete.merkleNodeOfNat, lifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      rw [hleft, hright]
      refine (ih (by omega) (2 * j) (by omega)).bind _ _ fun left =>
        (ih (by omega) (2 * j + 1) hj2).bind _ _ fun right => ?_
      have hnode := tag_nodeHash d.parameter ⟨level, by simp only [treeHeight]; omega⟩
        (Concrete.merkleNodeOfNat j) left right
      have hval : (Concrete.merkleNodeOfNat j).val = j := by
        simp [Concrete.merkleNodeOfNat, lifetime, treeHeight, Nat.mod_eq_of_lt hjlt]
      rw [hval] at hnode
      rw [← hnode]
      exact .refl _ _

/-! ## Under the prepared cache -/

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : Digest × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem realNode (h : Prepared seed d result cache) (level : Nat) (hlevel : level ≤ 32) (j : Nat)
    (hj : j < 2 ^ (32 - level)) :
    Resolves cache (simulateQ tagHash (leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash
        (m := OracleComp leanXmss.Generic.SchemeHashSpec) d.parameter seed level j))
      ((modelSecretKey d result).treeValue ⟨level, by simp [treeHeight]; omega⟩ (Concrete.merkleNodeOfNat j)) :=
  (erases_treeNode seed d level hlevel j hj).resolves h.prog_le (h.tree level hlevel j hj)

/-- The real key generation from `S` resolves to the model's public key. -/
theorem realKeygen (h : Prepared seed d result cache) :
    Resolves cache (Bridge.realKeygen seed)
      ((⟨result.1, d.parameter⟩ : leanXmss.HashSig.PublicKey),
        (⟨seed, d.parameter, d.prf, result.1⟩ : leanXmss.Generic.SecretKey)) := by
  rw [realKeygen_eq]
  have hkeys : cache (keysInput seed) = some d.param := h.prog_le (progCache_keys seed d)
  change Resolves cache (liftM (HashSpec.query (keysInput seed)) >>= _) _
  refine .query _ _ hkeys _ _ ?_
  have hroot := h.realNode 32 le_rfl 0 (by decide)
  have hnode : Concrete.merkleNodeOfNat 0 = Concrete.rootNode := rfl
  rw [hnode, h.rootValue] at hroot
  exact hroot.bind (.pure _)

end Prepared

end leanXmss.Security.Bridge
end

end
