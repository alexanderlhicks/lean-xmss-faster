module

public import Proof.Scheme.Addresses
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# One-time keys as chain keys

Lane 1 presamples the hidden chain values in one table, indexed by a `ChainKey`, the leaf index of
a one-time key. The chain walks, steps and inputs of a chain key are those of its leaf index.
-/

open OracleComp OracleSpec

namespace leanXmss.Security

/-- A one-time key, by its leaf index. -/
abbrev ChainKey := LeafIndex

/-- The address of a chain step of a key. -/
def ChainKey.chainDomain (key : ChainKey) (chain : ChainIndex) (step : ChainStep) : HashDomain :=
  .chain key chain step

/-- The address of a key's leaf. -/
def ChainKey.leafDomain (key : ChainKey) : HashDomain :=
  .leaf key

@[simp] theorem ChainKey.chainDomain_eq (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) : ChainKey.chainDomain leafIndex chain step =
      .chain leafIndex chain step := rfl

theorem ChainKey.chainDomain_injective {leftKey rightKey : ChainKey}
    {leftChain rightChain : ChainIndex} {leftStep rightStep : ChainStep}
    (heq : leftKey.chainDomain leftChain leftStep = rightKey.chainDomain rightChain rightStep) :
    leftKey = rightKey ∧ leftChain = rightChain ∧ leftStep = rightStep := by
  simp_all [ChainKey.chainDomain]

/-- The chain starts of a key. -/
def SecretKey.keyChainStart (secretKey : SecretKey) : ChainKey → ChainIndex → Digest :=
  secretKey.chainStart

@[simp] theorem SecretKey.keyChainStart_eq (secretKey : SecretKey) (leafIndex : LeafIndex) :
    secretKey.keyChainStart leafIndex = secretKey.chainStart leafIndex := rfl

namespace Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One chain step of a key. -/
def keyChainHash (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) : m Digest :=
  tweakableHash parameter (key.chainDomain chain step) (valueBytes value)

/-- A chain walk of a key, as `chainWalk`. -/
def keyChainWalk (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | position, steps + 1, value => do
      let previous ← keyChainWalk parameter key chain position steps value
      if hposition : position + steps < chainLength - 1 then
        keyChainHash parameter key chain ⟨position + steps, hposition⟩ previous
      else
        pure 0

theorem keyChainWalk_eq_chainWalk (parameter : PublicParameter) (leafIndex : LeafIndex)
    (chain : ChainIndex) (position steps : Nat) (value : Digest) :
    keyChainWalk (m := m) parameter leafIndex chain position steps value =
      chainWalk parameter leafIndex chain position steps value := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [keyChainWalk, chainWalk, ih]; rfl

namespace CacheView

/-- The input of a chain step of a key. -/
def keyChainInput (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : ChainStep) (value : Digest) : HashInput :=
  leanXmss.Security.tweakableHashInput parameter (key.chainDomain chain position)
    (Concrete.digestBytes value)

theorem keyChainInput_eq_iff (parameter : PublicParameter)
    (leftKey rightKey : ChainKey) (leftChain rightChain : ChainIndex)
    (leftStep rightStep : ChainStep) (leftValue rightValue : Digest) :
    keyChainInput parameter leftKey leftChain leftStep leftValue =
        keyChainInput parameter rightKey rightChain rightStep rightValue ↔
      leftKey = rightKey ∧ leftChain = rightChain ∧ leftStep = rightStep ∧
        leftValue = rightValue := by
  constructor
  · intro heq
    obtain ⟨hkey, hchain, hstep⟩ :=
      ChainKey.chainDomain_injective (domain_eq_of_tweakableHashInput_eq parameter heq)
    subst hkey hchain hstep
    exact ⟨rfl, rfl, rfl, Concrete.digestBytes_injective
      (payload_eq_of_tweakableHashInput_eq parameter _ heq)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem keyChainInput_atHashAddress (parameter : PublicParameter) (key : ChainKey)
    (chain : ChainIndex) (step : ChainStep) (value : Digest) :
    AtHashAddress parameter (key.chainDomain chain step)
      (keyChainInput parameter key chain step value) :=
  (atHashAddress_tweakableHashInput_iff parameter _ _ _).2 ⟨rfl, by simp⟩

/-- A chain step of a key, read from a cache. -/
def keyChainStep (cache : QueryCache HashSpec) (parameter : PublicParameter) (key : ChainKey)
    (chain : ChainIndex) (position : Nat) (value : Digest) : Digest :=
  if hposition : position < chainLength - 1 then
    digestAt cache (keyChainInput parameter key chain ⟨position, hposition⟩ value)
  else
    0

@[simp] theorem keyChainStep_eq_chainStep (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (leafIndex : LeafIndex) :
    keyChainStep cache parameter leafIndex = chainStep cache parameter leafIndex := rfl

theorem keyChainStep_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (key : ChainKey) (chain : ChainIndex) (position : Nat) (value : Digest)
    (hposition : position < chainLength - 1) :
    keyChainStep cache parameter key chain position value =
      digestAt cache (keyChainInput parameter key chain ⟨position, hposition⟩ value) := by
  simp [keyChainStep, hposition]

/-- The leaf input of a key. -/
def keyLeafInput (parameter : PublicParameter) (key : ChainKey)
    (endpoints : ChainIndex → Digest) : HashInput :=
  leanXmss.Security.tweakableHashInput parameter key.leafDomain (Concrete.leafPayload endpoints)

theorem keyLeafInput_eq_iff (parameter : PublicParameter) (leftKey rightKey : ChainKey)
    (left right : ChainIndex → Digest) :
    keyLeafInput parameter leftKey left = keyLeafInput parameter rightKey right ↔
      leftKey = rightKey ∧ left = right := by
  constructor
  · intro heq
    have hdomain := domain_eq_of_tweakableHashInput_eq parameter heq
    have hkey : leftKey = rightKey := by
      simp_all [ChainKey.leafDomain]
    subst hkey
    exact ⟨rfl, Concrete.leafPayload_injective
      (payload_eq_of_tweakableHashInput_eq parameter _ heq)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end CacheView

namespace CacheReplay

/-- The public chain ends of a key, replayed from a cache. -/
def keyOneTimePublicKey (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (key : ChainKey) : ChainIndex → Digest :=
  fun chain => Wots.walk (CacheView.keyChainStep cache parameter key chain) 0
    (chainLength - 1) (start key chain)

end CacheReplay

end Concrete

end leanXmss.Security
end

end
