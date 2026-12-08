module

public import Proof.Security.VerificationChainQuery
import all Init.Data.Array.Basic

section

@[expose] public section

/-!
# The model's key generation is natural in its monad

Simulating a computation of the model's key generation, written against one oracle capability, gives
the same computation against another, provided each hash query is simulated by a hash query.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

theorem nat_sequenceFin {ι : Type} {s₁ : OracleSpec ι} {m₂ : Type → Type} [Monad m₂] [LawfulMonad m₂]
    (impl : QueryImpl s₁ m₂) {α : Type} {n : Nat} (c : Fin n → OracleComp s₁ α) :
    simulateQ impl (Concrete.sequenceFin c) = Concrete.sequenceFin fun i => simulateQ impl (c i) := by
  induction n with
  | zero => simp [Concrete.sequenceFin]
  | succ n ih =>
      simp only [Concrete.sequenceFin, simulateQ_bind, simulateQ_pure, ih (fun i => c i.succ)]

variable {ι : Type} {s₁ : OracleSpec ι} [inst₁ : HasQuery HashSpec (OracleComp s₁)]
  {m₂ : Type → Type} [Monad m₂] [LawfulMonad m₂] [inst₂ : HasQuery HashSpec m₂]
  (impl : QueryImpl s₁ m₂)
  (hq : ∀ x, simulateQ impl (HasQuery.query (spec := HashSpec) (m := OracleComp s₁) x) =
    HasQuery.query (spec := HashSpec) (m := m₂) x)

include hq

theorem nat_tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    simulateQ impl (Concrete.tweakableHash (m := OracleComp s₁) parameter domain payload) =
      Concrete.tweakableHash (m := m₂) parameter domain payload := by
  simp only [Concrete.tweakableHash, Concrete.oracleHash, simulateQ_bind, simulateQ_pure, hq]

theorem nat_chainWalk (parameter : PublicParameter) (index : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    simulateQ impl (Concrete.chainWalk (m := OracleComp s₁) parameter index chain start steps value) =
      Concrete.chainWalk (m := m₂) parameter index chain start steps value := by
  induction steps with
  | zero => simp [Concrete.chainWalk]
  | succ steps ih =>
      rw [Concrete.chainWalk, Concrete.chainWalk, simulateQ_bind, ih]
      apply bind_congr
      intro previous
      split
      · exact nat_tweakableHash impl hq _ _ _
      · simp

theorem nat_treeNode (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    simulateQ impl (Concrete.treeNode (m := OracleComp s₁) parameter secret levels node) =
      Concrete.treeNode (m := m₂) parameter secret levels node := by
  induction levels generalizing node with
  | zero =>
      simp only [Concrete.treeNode_zero_eq, Concrete.leafAt, Concrete.oneTimePublicKey, Concrete.leafHash,
        simulateQ_bind, nat_sequenceFin impl, nat_chainWalk impl hq, nat_tweakableHash impl hq]
  | succ levels ih =>
      simp only [Concrete.treeNode_succ_eq, simulateQ_bind, ih]
      apply bind_congr
      intro left
      apply bind_congr
      intro right
      split
      · exact nat_tweakableHash impl hq _ _ _
      · simp

theorem nat_honestKeygen (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    simulateQ impl (Concrete.honestKeygen (m := OracleComp s₁) parameter secret) =
      Concrete.honestKeygen (m := m₂) parameter secret := by
  simp only [Concrete.honestKeygen, nat_treeNode impl hq]

end leanXmss.Security.Bridge
end

end
