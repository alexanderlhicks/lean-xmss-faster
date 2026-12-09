module

public import Proof.Reduction.RequestSampling

section

@[expose] public section

/-!
# The real scheme's honest computations

With every derivation programmed, a real tree node is the model's node with the derivation queries
erased. The real key generation makes exactly `keygenQueries` hash calls: the seed hash, then
`keygenQueries - 1` from the scheme's seed `S`.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-- The hash calls of the real key generation: the seed hash, the parameter and the tree. -/
def keygenQueries : Nat := 2 + 2 ^ 32 * (72 + 216 + 1) + 2 ^ 32 - 1

theorem keygenQueries_eq : keygenQueries = 2 ^ 32 * 290 + 1 := by decide

/-- The real key generation from the scheme's seed `S`, after the seed hash. -/
def realKeygen (seed : MasterSeed) : OracleComp HashSpec (leanXmss.HashSig.PublicKey × leanXmss.Generic.SchemeSeedKey) :=
  (do
    let parameter ← leanXmss.Generic.Verification.thWithHash 0 (leanXmss.Generic.keygenDomainFields .parameter)
      (leanXmss.Generic.KeyGenerationAndSigning.parameterPayload seed)
    let root ← leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash parameter seed leanXmss.Generic.logLifetime 0
    return (⟨root, parameter⟩, ⟨seed, parameter⟩) : OracleComp leanXmss.Generic.HashSpec _)

theorem keygenFromSeed_eq (keySeed : MasterSeed) :
    leanXmss.Generic.KeyGenerationAndSigning.keygenFromSeedWithHash keySeed =
      (leanXmss.Generic.schemeSeed keySeed : OracleComp leanXmss.Generic.HashSpec MasterSeed) >>= realKeygen := rfl

/-! ## Counts -/

theorem queryCount_oracleHash (x : HashInput) :
    QueryCount (Concrete.oracleHash x : OracleComp HashSpec HashOutput) 1 := by
  change QueryCount (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput) 1
  rw [← bind_pure (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput)]
  exact .query x _ 0 fun a => .pure a

theorem queryCount_realHash (parameter : PublicParameter) (domain : leanXmss.Generic.HashDomain)
    (payload : HashInput) :
    QueryCount (leanXmss.Generic.Verification.tweakableHashWithHash parameter domain payload :
      OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) 1 := by
  unfold leanXmss.Generic.Verification.tweakableHashWithHash leanXmss.Generic.Verification.thWithHash
  have h := (queryCount_oracleHash (leanXmss.Generic.tweakableHashInput parameter domain payload)).bind
    (f := fun output => (pure (leanXmss.HashSig.truncateHash output) : OracleComp HashSpec leanXmss.HashSig.Digest))
    fun _ => QueryCount.pure _
  exact h

theorem queryCount_realChainWalk (parameter : PublicParameter)
    (key : leanXmss.Generic.LeafIndex) (chain : ChainIndex) (start steps : Nat)
    (hsteps : start + steps ≤ chainLength - 1) (value : Digest) :
    QueryCount (leanXmss.Generic.Verification.chainWalkWithHash parameter key chain start steps value :
      OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) steps := by
  induction steps with
  | zero => exact .pure _
  | succ steps ih =>
      rw [leanXmss.Generic.Verification.chainWalk_eq_succ]
      refine (ih (by omega)).bind fun previous => ?_
      rw [dite_eq_left (show start + steps < leanXmss.HashSig.chainLength - 1 by
        simp only [chainLength, winternitzBits, leanXmss.HashSig.chainLength, leanXmss.HashSig.winternitzBits] at hsteps ⊢
        omega)]
      exact queryCount_realHash _ _ _

theorem queryCount_otsSecrets (parameter : PublicParameter)
    (key : leanXmss.Generic.LeafIndex) (seed : MasterSeed) :
    QueryCount (leanXmss.Generic.KeyGenerationAndSigning.otsSecretsWithHash parameter key seed :
      OracleComp leanXmss.Generic.HashSpec (leanXmss.Generic.ChainIndex → leanXmss.HashSig.Digest)) 72 := by
  unfold leanXmss.Generic.KeyGenerationAndSigning.otsSecretsWithHash
  rw [sequenceFin_eq]
  exact QueryCount.sequenceFin (k := numChains) (n := 1) fun chain =>
    (queryCount_oracleHash (leanXmss.Generic.keygenHashInput parameter (.oneTimeChain key chain)
        seed)).bind
      (f := fun output => (pure (leanXmss.HashSig.truncateHash output) :
          OracleComp HashSpec leanXmss.HashSig.Digest)) fun _ => QueryCount.pure _

/-- The hash calls of a real node at `level`, its subtree's one-time keys included. -/
def nodeQueries (level : Nat) : Nat := 2 ^ level * (72 + 216 + 1) + 2 ^ level - 1

theorem queryCount_realTreeNode (parameter : PublicParameter) (seed : MasterSeed)
    (level node : Nat) :
    QueryCount (leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash parameter seed level node :
      OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest) (nodeQueries level) := by
  induction level generalizing node with
  | zero =>
      rw [leanXmss.Generic.KeyGenerationAndSigning.treeNode_eq_zero]
      unfold leanXmss.Generic.KeyGenerationAndSigning.oneTimePublicKeyWithHash
          leanXmss.Generic.Verification.leafHashWithHash
      simp only [sequenceFin_eq, bind_assoc]
      rw [show nodeQueries 0 = 72 + (numChains * 3 + 1) by decide]
      refine (queryCount_otsSecrets parameter _ seed).bind fun secrets => ?_
      refine (QueryCount.sequenceFin fun chain => queryCount_realChainWalk parameter _ chain 0
        (leanXmss.HashSig.chainLength - 1) (by decide) (secrets chain)).bind fun endpoints => ?_
      exact queryCount_realHash _ _ _
  | succ level ih =>
      rw [leanXmss.Generic.KeyGenerationAndSigning.treeNode_eq_succ]
      have hcount : nodeQueries (level + 1) = nodeQueries level + (nodeQueries level + 1) := by
        simp only [nodeQueries, pow_succ]
        have : 1 ≤ 2 ^ level := Nat.one_le_two_pow
        omega
      rw [hcount]
      exact (ih (2 * node)).bind fun _ => (ih (2 * node + 1)).bind fun _ => queryCount_realHash _ _ _

theorem queryCount_realKeygen (seed : MasterSeed) :
    QueryCount (realKeygen seed) (keygenQueries - 1) := by
  unfold realKeygen leanXmss.Generic.Verification.thWithHash
  rw [bind_assoc, show keygenQueries - 1 = 1 + (0 + (nodeQueries leanXmss.Generic.logLifetime + 0)) by decide]
  refine (queryCount_oracleHash _).bind fun output => (QueryCount.pure _).bind fun parameter => ?_
  exact (queryCount_realTreeNode _ _ _ _).bind fun _ => .pure _

/-! ## Erasing the derivations -/

theorem otsSecrets_resolves (seed : MasterSeed) (d : Derivations) (index : LeafIndex) :
    Resolves (progCache seed d) (leanXmss.Generic.KeyGenerationAndSigning.otsSecretsWithHash d.parameter index seed :
      OracleComp leanXmss.Generic.HashSpec (leanXmss.Generic.ChainIndex → leanXmss.HashSig.Digest)) (d.secret index) := by
  unfold leanXmss.Generic.KeyGenerationAndSigning.otsSecretsWithHash
  rw [sequenceFin_eq]
  refine Resolves.sequenceFin (v := fun chain => truncateHash (d.ots (index, chain))) fun chain => ?_
  have h := progCache_ots seed d (index, chain)
  change Resolves _ (liftM (HashSpec.query (otsInput d.parameter seed (index, chain))) >>= fun output =>
    (pure (truncateHash output) : OracleComp HashSpec Digest)) _
  exact .query _ _ h _ _ (.pure _)

theorem leafKey_eq (j : Nat) :
    (⟨j % leanXmss.Generic.lifetime, Nat.mod_lt _ (by decide)⟩ : leanXmss.Generic.LeafIndex) = Concrete.merkleNodeOfNat j :=
  rfl

/-- A real node is the model's with its derivations erased. -/
theorem erases_treeNode (seed : MasterSeed) (d : Derivations) (level : Nat) (hlevel : level ≤ 32)
    (j : Nat) (hj : j < 2 ^ (32 - level)) :
    Erases (progCache seed d) (leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash d.parameter seed level j :
        OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest)
      (Concrete.treeNode d.parameter d.secret level (Concrete.merkleNodeOfNat j)) := by
  induction level generalizing j with
  | zero =>
      rw [leanXmss.Generic.KeyGenerationAndSigning.treeNode_eq_zero, Concrete.treeNode_zero_eq,
          leafKey_eq j]
      unfold leanXmss.Generic.KeyGenerationAndSigning.oneTimePublicKeyWithHash Concrete.leafAt
          Concrete.oneTimePublicKey
      rw [bind_assoc]
      apply (erases_pure_of_resolves (otsSecrets_resolves seed d _)).bind_known
      simp only [sequenceFin_eq, chainWalk_eq, leafHash_eq]
      exact .refl _ _
  | succ level ih =>
      rw [leanXmss.Generic.KeyGenerationAndSigning.treeNode_eq_succ, Concrete.treeNode_succ_eq]
      simp only [dite_eq_left (show level < treeHeight by simp only [treeHeight]; omega)]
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
      have hnode := nodeHash_eq d.parameter ⟨level, by simp only [treeHeight]; omega⟩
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
    Resolves cache (leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash d.parameter seed level j :
        OracleComp leanXmss.Generic.HashSpec leanXmss.HashSig.Digest)
      ((modelSecretKey d result).treeValue ⟨level, by simp [treeHeight]; omega⟩ (Concrete.merkleNodeOfNat j)) :=
  (erases_treeNode seed d level hlevel j hj).resolves h.prog_le (h.tree level hlevel j hj)

/-- The real key generation from `S` resolves to the model's public key. -/
theorem realKeygen (h : Prepared seed d result cache) :
    Resolves cache (Bridge.realKeygen seed)
      ((⟨result.1, d.parameter⟩ : leanXmss.HashSig.PublicKey), (⟨seed, d.parameter⟩ : leanXmss.Generic.SchemeSeedKey)) := by
  unfold Bridge.realKeygen leanXmss.Generic.Verification.thWithHash
  rw [bind_assoc]
  have hparam : cache (paramInput seed) = some d.param := h.prog_le (progCache_param seed d)
  change Resolves cache (liftM (HashSpec.query (paramInput seed)) >>= _) _
  refine .query _ _ hparam _ _ ?_
  rw [pure_bind]
  have hroot := h.realNode 32 le_rfl 0 (by decide)
  have hnode : Concrete.merkleNodeOfNat 0 = Concrete.rootNode := rfl
  rw [hnode, h.rootValue] at hroot
  exact hroot.bind (.pure _)

end Prepared

end leanXmss.Security.Bridge
end

end
