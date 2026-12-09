module

public import Proof.Reduction.TrialSampling

section

@[expose] public section

/-!
# The seed derivations of the real scheme

Every input of the real scheme that contains the scheme's seed `S`: the parameter, the 72 chain-start
derivations of each one-time key and the randomizer base `R0(idx, m)` of every request. Their
answers are presampled into a programmed cache; no tweakable hash input is one of them.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

open Seeded

/-- A one-time key and one of its chains: one seed derivation, `Th(P, A_prf(i, e), S)`. -/
abbrev OtsPos := LeafIndex × ChainIndex
/-- Every derivation answer. -/
structure Derivations where
  param : HashOutput
  ots : OtsPos → HashOutput
  rnd : RandomizerOutputs

def paramInput (seed : MasterSeed) : HashInput :=
  leanXmss.Generic.thInput 0 (leanXmss.Generic.keygenDomainFields .parameter)
    (leanXmss.Generic.KeyGenerationAndSigning.parameterPayload seed)

/-- What follows the seed in the parameter's payload: the first and the last leaf index. -/
def paramSuffix : HashInput :=
  bytesLE 4 (BitVec.ofNat 32 0) ++ bytesLE 4 (BitVec.ofNat 32 (leanXmss.Generic.lifetime - 1))

def otsInput (parameter : PublicParameter) (seed : MasterSeed) (pos : OtsPos) : HashInput :=
  leanXmss.Generic.keygenHashInput parameter (.oneTimeChain pos.1 pos.2) seed

def rndInput (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) : HashInput :=
  leanXmss.Generic.randomizerHashInput parameter request.leafIndex seed request.message

/-! ## Input layout -/

theorem paramInput_eq (seed : MasterSeed) :
    paramInput seed =
      paddedBytes 0 ++ fieldBytes (tweakFields 5 0 0 0) ++ (bytesLE 32 seed ++ paramSuffix) := by
  simp only [paramInput, leanXmss.Generic.thInput, leanXmss.Generic.KeyGenerationAndSigning.parameterPayload, paramSuffix,
    List.append_assoc]
  rfl

theorem otsInput_eq (parameter : PublicParameter) (seed : MasterSeed) (pos : OtsPos) :
    otsInput parameter seed pos =
      paddedBytes parameter ++ fieldBytes (tweakFields 0 0 pos.2.val pos.1.val) ++ bytesLE 32 seed :=
  rfl

theorem rndInput_eq (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) :
    rndInput parameter seed request =
      paddedBytes parameter ++ fieldBytes (tweakFields 7 0 0 request.leafIndex.val) ++
        (bytesLE 32 seed ++ bytesLE 32 request.message) := by
  simp only [rndInput, leanXmss.Generic.randomizerHashInput, List.append_assoc]
  rfl

theorem tweakableHashInput_eq (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    tweakableHashInput parameter domain payload =
      paddedBytes parameter ++ fieldBytes (hashDomainFields domain) ++ (payload ++ domainSuffix domain) := by
  simp only [tweakableHashInput, tweakBytes, List.append_assoc]

/-- `pad(P) || A || payload` determines `P`, the address and the payload. -/
theorem prefix_inj {parameter parameter' : PublicParameter} {fields fields' : TweakFields}
    {payload payload' : HashInput}
    (h : paddedBytes parameter ++ fieldBytes fields ++ payload =
      paddedBytes parameter' ++ fieldBytes fields' ++ payload') :
    parameter = parameter' ∧ fields = fields' ∧ payload = payload' := by
  obtain ⟨hprefix, hpayload⟩ := List.append_inj h (by simp)
  obtain ⟨hparameter, hfields⟩ := List.append_inj hprefix (by simp)
  exact ⟨paddedBytes_injective hparameter, fieldBytes_injective hfields, hpayload⟩

theorem ofNat_inj {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem hi_of_fields {a b c d a' b' c' d' : Nat} (h : tweakFields a b c d = tweakFields a' b' c' d')
    (hc : c < 2 ^ 24) (hc' : c' < 2 ^ 24) : c = c' := ofNat_inj hc hc' (congrArg TweakFields.hi h)

theorem lo_of_fields {a b c d a' b' c' d' : Nat} (h : tweakFields a b c d = tweakFields a' b' c' d')
    (hd : d < 2 ^ 32) (hd' : d' < 2 ^ 32) : d = d' := ofNat_inj hd hd' (congrArg TweakFields.lo h)

theorem leaf_lt (index : LeafIndex) : index.val < 2 ^ 32 := index.isLt

theorem chain_lt (chain : ChainIndex) : chain.val < 72 := chain.isLt

/-! ## Distinct inputs -/

/-- An input of the model's verification hashes. -/
def Tweakable (input : HashInput) : Prop :=
  ∃ parameter domain payload, input = tweakableHashInput parameter domain payload

theorem tweakable_tag {input : HashInput} (h : Tweakable input) {parameter : PublicParameter}
    {fields : TweakFields} {payload : HashInput}
    (hinput : input = paddedBytes parameter ++ fieldBytes fields ++ payload) :
    fields.tag = 1 ∨ fields.tag = 2 ∨ fields.tag = 3 ∨ fields.tag = 12 := by
  obtain ⟨parameter', domain, payload', rfl⟩ := h
  rw [tweakableHashInput_eq] at hinput
  have hfields := (prefix_inj hinput).2.1
  rw [← hfields, hashDomainFields_tag]
  cases domain <;> simp [hashDomainTag]

theorem not_tweakable_of_tag {input : HashInput} {parameter : PublicParameter} {fields : TweakFields}
    {payload : HashInput} (hinput : input = paddedBytes parameter ++ fieldBytes fields ++ payload)
    (htag : fields.tag = 0 ∨ fields.tag = 5 ∨ fields.tag = 7) : ¬Tweakable input := by
  intro h
  have := tweakable_tag h hinput
  rcases htag with htag | htag | htag <;> rw [htag] at this <;> revert this <;> decide

theorem paramInput_not_tweakable (seed : MasterSeed) : ¬Tweakable (paramInput seed) :=
  not_tweakable_of_tag (paramInput_eq seed) (by decide)

theorem otsInput_not_tweakable (parameter : PublicParameter) (seed : MasterSeed) (pos : OtsPos) :
    ¬Tweakable (otsInput parameter seed pos) :=
  not_tweakable_of_tag (otsInput_eq parameter seed pos) (Or.inl rfl)

theorem rndInput_not_tweakable (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) :
    ¬Tweakable (rndInput parameter seed request) :=
  not_tweakable_of_tag (rndInput_eq parameter seed request) (Or.inr (Or.inr rfl))

theorem otsInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (otsInput parameter seed) := by
  intro left right h
  rw [otsInput_eq, otsInput_eq] at h
  have hf := (prefix_inj h).2.1
  have hhi := hi_of_fields hf (by have := chain_lt left.2; omega) (by have := chain_lt right.2; omega)
  have hlo := lo_of_fields hf (leaf_lt left.1) (leaf_lt right.1)
  exact Prod.ext (Fin.ext hlo) (Fin.ext hhi)

theorem rndInput_injective (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (rndInput parameter seed) := by
  intro left right h
  rw [rndInput_eq, rndInput_eq] at h
  obtain ⟨-, hf, hpayload⟩ := prefix_inj h
  have hlo := lo_of_fields hf (leaf_lt left.leafIndex) (leaf_lt right.leafIndex)
  have hm := bytesLE_injective 32 (List.append_inj hpayload (by simp)).2
  cases left
  cases right
  simp only [SignRequest.mk.injEq]
  exact ⟨Fin.ext hlo, hm⟩

theorem otsInput_ne_param (parameter : PublicParameter) (seed seed' : MasterSeed) (pos : OtsPos) :
    otsInput parameter seed pos ≠ paramInput seed' := by
  intro h
  rw [otsInput_eq, paramInput_eq] at h
  have h' : BitVec.ofNat 5 0 = BitVec.ofNat 5 5 := congrArg TweakFields.tag (prefix_inj h).2.1
  exact absurd h' (by decide)

theorem rndInput_ne_keygen (parameter parameter' : PublicParameter) (seed : MasterSeed)
    (request : SignRequest) (fields : TweakFields) (payload : HashInput)
    (hfields : fields.tag = 0 ∨ fields.tag = 5) :
    rndInput parameter seed request ≠ paddedBytes parameter' ++ fieldBytes fields ++ payload := by
  intro h
  rw [rndInput_eq] at h
  have h' : BitVec.ofNat 5 7 = fields.tag := congrArg TweakFields.tag (prefix_inj h).2.1
  rcases hfields with hf | hf <;> rw [hf] at h' <;> exact absurd h' (by decide)

/-! ## Seed hits -/

theorem typeByte_eq (parameter : PublicParameter) (fields : TweakFields) (rest : HashInput) :
    (paddedBytes parameter ++ fieldBytes fields ++ rest).getD 39 0 =
      UInt8.ofBitVec (fields.step ++ fields.tag) := by
  simp [paddedBytes, fieldBytes, bytesLE, List.getD_eq_getElem?_getD]

theorem seedHit_of_prefix {parameter : PublicParameter} {fields : TweakFields} {seed : MasterSeed}
    {rest : HashInput} (htype : UInt8.ofBitVec (fields.step ++ fields.tag) = 0 ∨
      UInt8.ofBitVec (fields.step ++ fields.tag) = 5 ∨
      UInt8.ofBitVec (fields.step ++ fields.tag) = 7) :
    DerivationSeedHit (paddedBytes parameter ++ fieldBytes fields ++ (bytesLE 32 seed ++ rest)) seed := by
  refine ⟨?_, by simp [List.drop_append, List.take_append]⟩
  unfold DerivationAddressType
  rw [typeByte_eq]
  exact htype

theorem paramInput_seedHit (seed : MasterSeed) : DerivationSeedHit (paramInput seed) seed := by
  rw [paramInput_eq]
  exact seedHit_of_prefix (Or.inr (Or.inl (by
    show UInt8.ofBitVec (BitVec.ofNat 3 0 ++ BitVec.ofNat 5 5) = 5
    decide)))

theorem otsInput_seedHit (parameter : PublicParameter) (seed : MasterSeed) (pos : OtsPos) :
    DerivationSeedHit (otsInput parameter seed pos) seed := by
  have h := seedHit_of_prefix (parameter := parameter)
    (fields := tweakFields 0 0 pos.2.val pos.1.val) (seed := seed) (rest := [])
    (Or.inl (by
      show UInt8.ofBitVec (BitVec.ofNat 3 0 ++ BitVec.ofNat 5 0) = 0
      decide))
  rw [List.append_nil] at h
  rw [otsInput_eq]
  exact h

theorem rndInput_seedHit (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) :
    DerivationSeedHit (rndInput parameter seed request) seed := by
  rw [rndInput_eq]
  exact seedHit_of_prefix (Or.inr (Or.inr (by
    show UInt8.ofBitVec (BitVec.ofNat 3 0 ++ BitVec.ofNat 5 7) = 7
    decide)))

end leanXmss.Security.Bridge
end

end
