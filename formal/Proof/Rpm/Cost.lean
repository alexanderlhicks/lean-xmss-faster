module

public import Proof.Transfer.CostCombinators
public import Proof.Generic.Definitions

@[expose] public section

/-!
# leanXMSS's worst-case permutation calls

Bounds on every path (`QueryCostAtMost`, in calls of `π`) of the proofs' leanXMSS over `π`:
key generation (`keygenFromSeed_cost`), the signer of one request, its randomizer grinding at the
cap of `2^32` trials included (`sign_cost`), and the verifier (`verify_cost`). Every tweakable hash
hashes at most `48 + 2304` bytes, so makes at most `18` calls (`th_cost`); the bounds are crude,
and only enter the sponge's term `Q² / 2^509` of the transfer to the random-permutation model
(`leanXmss.Transfer.SufCma.advantageAtMost_of_romBoundAdv`). The exact costs of `Scheme/Spec.lean`
are `Proof/Costs/`'s.
-/

open OracleComp OracleSpec
open leanXmss.HashSig leanXmss.HashSig.OverPermutation

namespace leanXmss.Generic.Cost

open leanXmss.Model leanXmss.Transfer

-- Elaborating a combinator's bound at a literal size otherwise unfolds the combinator.
attribute [local irreducible] sequenceFin walkChain foldPath buildTree

open leanXmss.Generic

/-- The permutation calls of a tweakable hash, at most: `⌊(48 + 2304) / 136⌋ + 1`. -/
def thCost : ℕ := 18

theorem padDigest_length (value : Digest) : (padDigest value).length = 32 := by
  simp [padDigest, littleEndianBytes]

theorem thInput_length (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    (thInput parameter fields payload).length = 48 + payload.length := by
  simp [thInput, hasherInput, addressBytes, littleEndianBytes, padDigest_length]
  omega

theorem flatMap_length_const {α β : Type} (f : α → List β) (k : ℕ) (hf : ∀ x, (f x).length = k) :
    ∀ l : List α, (l.flatMap f).length = k * l.length
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, flatMap_length_const f k hf l, List.length_cons]
    ring

theorem digestsPayload_length {n : ℕ} (d : Fin n → Digest) : (digestsPayload d).length = 32 * n := by
  have h := flatMap_length_const padDigest 32 padDigest_length (List.ofFn d)
  rw [List.length_ofFn] at h
  exact h

theorem th_cost (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput)
    (h : payload.length ≤ 2304) :
    QueryCostAtMost (th queryPermutation parameter fields payload) permutationCallCost thCost := by
  unfold th
  exact ((keccakHash_cost_le _ (k := 17) (by rw [thInput_length]; omega)).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp [thCost])

theorem schemeSeedOf_cost (s : MasterSeed) :
    QueryCostAtMost (schemeSeedOf queryPermutation s) permutationCallCost 1 :=
  keccakHash_cost_le _ (k := 0) (by simp [seedTag, littleEndianBytes])

/-! ## The verifier -/

namespace Verification

open leanXmss.Generic.Verification

theorem chainWalk_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (start steps : ℕ) (v : Digest) :
    QueryCostAtMost (chainWalk queryPermutation parameter key chainIndex start steps v)
      permutationCallCost (steps * thCost) :=
  walkChain_cost _ thCost (fun _ _ ↦ th_cost _ _ _ (by
    simp [chainPayload, littleEndianBytes, padDigest_length])) start steps v

theorem recoverChain_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (v : Digest) :
    QueryCostAtMost (recoverChain queryPermutation parameter key chainIndex digit v)
      permutationCallCost (3 * thCost) :=
  (chainWalk_cost _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

theorem leafHash_cost (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    QueryCostAtMost (leafHash queryPermutation parameter key endpoints) permutationCallCost
      thCost :=
  th_cost _ _ _ (by rw [digestsPayload_length]; simp [chainCount])

theorem messageDigest_cost (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) :
    QueryCostAtMost (messageDigest queryPermutation parameter key message randomizer)
      permutationCallCost thCost :=
  th_cost _ _ _ (by simp [littleEndianBytes, padDigest_length])

/-- The calls of a one-time leaf's recovery. -/
def otsLeafCost : ℕ := thCost + chainCount * (3 * thCost) + thCost

theorem otsLeaf_cost (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) (values : ChainIndex → Digest) :
    QueryCostAtMost (otsLeaf queryPermutation parameter key message randomizer values)
      permutationCallCost otsLeafCost := by
  unfold otsLeaf
  refine ((messageDigest_cost parameter key message randomizer).bind fun digest ↦ ?_).mono
    (Q := thCost + (chainCount * (3 * thCost) + thCost)) (by simp [otsLeafCost]; omega)
  split
  · exact ((sequenceFin_cost _ _ fun i ↦ recoverChain_cost _ _ _ _ _).bind fun endpoints ↦
      (leafHash_cost _ _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by simp)
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

theorem treeFold_cost (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (v : Digest) :
    QueryCostAtMost (treeFold queryPermutation parameter key path levels v)
      permutationCallCost (levels * thCost) :=
  foldPath_cost _ thCost (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [nodePayload, padDigest_length]))
    _ _ levels v

/-- The verifier's calls. -/
def verifyCost : ℕ := otsLeafCost + logLifetime * thCost

theorem verify_cost (publicKey : PublicKey) (message : Message) (signature : Signature) :
    QueryCostAtMost (verify queryPermutation publicKey message signature) permutationCallCost
      verifyCost := by
  unfold verify
  refine ((otsLeaf_cost _ _ _ _ _).bind fun leaf ↦ ?_).mono
    (Q := otsLeafCost + logLifetime * thCost) le_rfl
  cases leaf with
  | none => exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  | some _ =>
    exact (QueryCostAtMost.bind (treeFold_cost _ _ _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp)

end Verification

/-! ## Key generation and the signer -/

namespace KeyGenerationAndSigning

open leanXmss.Generic.Verification leanXmss.Generic.KeyGenerationAndSigning

/-- The calls of a one-time key's secrets. -/
def otsSecretsCost : ℕ := chainCount * thCost

theorem otsSecrets_cost (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    QueryCostAtMost (otsSecrets queryPermutation parameter key seed) permutationCallCost
      otsSecretsCost := by
  unfold otsSecrets
  exact sequenceFin_cost _ _ fun _ ↦ th_cost _ _ _ (by simp [littleEndianBytes])

/-- The calls of a one-time public key. -/
def oneTimePublicKeyCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

theorem oneTimePublicKey_cost (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    QueryCostAtMost (oneTimePublicKey queryPermutation parameter key seed)
      permutationCallCost oneTimePublicKeyCost := by
  unfold oneTimePublicKey
  exact (otsSecrets_cost _ _ _).bind fun _ ↦ sequenceFin_cost _ _ fun _ ↦
    (Verification.chainWalk_cost _ _ _ _ _ _).mono
      (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

/-- The calls of opening a one-time key once its digest is found. -/
def openCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

theorem otsSignFrom_cost (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed)
    (message : Message) (randomizerBase : Randomizer) :
    ∀ attempts trial, QueryCostAtMost
      (otsSignFrom queryPermutation parameter key seed message randomizerBase attempts trial)
      permutationCallCost (attempts * thCost + openCost)
  | 0, _ => by
    simp only [otsSignFrom]
    exact isWeightBound_pure _ _ _
  | attempts + 1, trial => by
    simp only [otsSignFrom]
    refine ((Verification.messageDigest_cost parameter key message _).bind
      fun digest ↦ ?_).mono (Q := thCost + (attempts * thCost + openCost)) (by
        rw [Nat.succ_mul]; omega)
    split
    next encoding _ =>
      refine (QueryCostAtMost.bind (otsSecrets_cost _ _ _) fun _ ↦
        QueryCostAtMost.bind (sequenceFin_cost (3 * thCost) _ fun i ↦ ?_) fun _ ↦
          isWeightBound_pure _ _ 0).mono (by simp [openCost])
      · refine (Verification.chainWalk_cost _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ ?_)
        have := (encoding i).isLt
        simp only [chainLength, winternitzBits] at this
        omega
    · exact otsSignFrom_cost parameter key seed message randomizerBase attempts (trial + 1)

/-- The calls of a one-time signature: the randomizer base, the grinding at its cap, the opening. -/
def otsSignCost : ℕ := thCost + (randomizerAttemptLimit * thCost + openCost)

theorem otsSign_cost (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed)
    (message : Message) :
    QueryCostAtMost (otsSign queryPermutation parameter key seed message)
      permutationCallCost otsSignCost := by
  unfold otsSign
  exact (th_cost _ _ _ (by simp [littleEndianBytes])).bind fun _ ↦
    otsSignFrom_cost _ _ _ _ _ _ _

/-- The calls of a tree node at level `32` or below, crudely. -/
def treeNodeCost : ℕ := 2 ^ logLifetime * (oneTimePublicKeyCost + thCost) +
  (2 ^ logLifetime - 1) * thCost

theorem treeNode_cost (parameter : PublicParameter) (seed : MasterSeed)
    (level index : ℕ) (hl : level ≤ logLifetime) :
    QueryCostAtMost (treeNode queryPermutation parameter seed level index)
      permutationCallCost treeNodeCost := by
  unfold treeNode
  refine (buildTree_cost _ _ (oneTimePublicKeyCost + thCost) thCost
    (fun _ ↦ (oneTimePublicKey_cost _ _ _).bind fun _ ↦ Verification.leafHash_cost _ _ _)
    (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [nodePayload, padDigest_length])) level index).mono ?_
  have hp : 2 ^ level ≤ 2 ^ logLifetime := Nat.pow_le_pow_right (by norm_num) hl
  unfold treeNodeCost
  gcongr

/-- The calls of an authentication path. -/
def treePathCost : ℕ := logLifetime * treeNodeCost

theorem treePath_cost (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    QueryCostAtMost (treePath queryPermutation parameter seed key) permutationCallCost
      treePathCost :=
  sequenceFin_cost _ _ fun level ↦ treeNode_cost _ _ _ _ level.isLt.le

/-- Key generation's calls. -/
def keygenCost : ℕ := 1 + (thCost + treeNodeCost)

theorem keygenFromSeed_cost (s : MasterSeed) :
    QueryCostAtMost (keygenFromSeed queryPermutation s) permutationCallCost keygenCost := by
  unfold keygenFromSeed publicParameterOf
  exact (QueryCostAtMost.bind (schemeSeedOf_cost s) fun _ ↦
    QueryCostAtMost.bind (th_cost _ _ _ (by simp [littleEndianBytes])) fun _ ↦
    QueryCostAtMost.bind (treeNode_cost _ _ _ _ le_rfl) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp [keygenCost])

/-- A signing request's calls. -/
def signCost : ℕ := 1 + (otsSignCost + treePathCost)

theorem sign_cost (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    QueryCostAtMost (sign queryPermutation secretKey leafIndex message) permutationCallCost
      signCost := by
  unfold sign signWithSchemeSeed
  refine (schemeSeedOf_cost _).bind fun seed ↦ ?_
  refine ((otsSign_cost _ _ _ _).bind fun o ↦ ?_).mono (Q := otsSignCost + treePathCost) le_rfl
  rcases o with _ | ⟨_, _⟩
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  · exact (QueryCostAtMost.bind (treePath_cost _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp)

end KeyGenerationAndSigning

open KeyGenerationAndSigning Verification

/-- The proofs' key generation (`leanXmss.Generic.RandomPermutationModel.sufCmaScheme`). -/
theorem sufCmaScheme_generateKeys_cost (seed : MasterSeed) :
    QueryCostAtMost (RandomPermutationModel.sufCmaScheme.generateKeys seed) permutationCallCost
      keygenCost :=
  keygenFromSeed_cost seed

/-- The proofs' signer, on one request. -/
theorem sufCmaScheme_sign_cost (secretKey : SecretKey) (request : SigningRequest) :
    QueryCostAtMost (RandomPermutationModel.sufCmaScheme.sign secretKey request)
      permutationCallCost signCost :=
  sign_cost _ _ _

/-- The proofs' verifier. -/
theorem sufCmaScheme_verify_cost (publicKey : PublicKey) (forgery : Forgery) :
    QueryCostAtMost (RandomPermutationModel.sufCmaScheme.verify publicKey forgery)
      permutationCallCost verifyCost :=
  verify_cost _ _ _

end leanXmss.Generic.Cost
