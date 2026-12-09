module

public import Proof.Security.Bridge.Model

section

@[expose] public section

/-!
# The real game's hash calls

Static bounds on the real scheme's hash calls: key generation makes `keygenQueries`, a signature at
most `realSignCalls` (its `2^32` randomizer trials and the path it rebuilds), and verification
`realVerifyCalls`. With the adversary's own calls and requests bounded, so is the whole game.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

set_option backward.isDefEq.respectTransparency false

local notation "RH" => OracleComp leanXmss.Generic.HashSpec

/- A tree node at the literal height `32` unfolds to `2^32` leaves under `whnf`. -/
attribute [local irreducible] leanXmss.Generic.logLifetime

theorem QueryCount.total {ι : Type} {spec : OracleSpec ι} {α : Type} {c : OracleComp spec α} {n : Nat}
    (h : QueryCount c n) : IsTotalQueryBound c n := by
  induction h with
  | pure a => exact isQueryBound_pure _ _ _ _
  | query x next n _ ih =>
      rw [isTotalQueryBound_query_bind_iff]
      exact ⟨Nat.succ_pos _, fun a => by simpa using ih a⟩

theorem tbind {ι : Type} {spec : OracleSpec ι} {α β : Type} {first : OracleComp spec α}
    {next : α → OracleComp spec β} {a b n : Nat}
    (h1 : IsTotalQueryBound first a) (h2 : ∀ value, IsTotalQueryBound (next value) b) (h : a + b ≤ n) :
    IsTotalQueryBound (first >>= next) n :=
  (isTotalQueryBound_bind h1 h2).mono h

theorem tpure {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α) (n : Nat) :
    IsTotalQueryBound (pure a : OracleComp spec α) n :=
  isQueryBound_pure _ _ _ _

theorem total_thWithHash (parameter : PublicParameter) (fields : leanXmss.Generic.TweakFields) (payload : HashInput) :
    IsTotalQueryBound (leanXmss.Generic.Verification.thWithHash parameter fields payload : RH leanXmss.HashSig.Digest) 1 := by
  unfold leanXmss.Generic.Verification.thWithHash
  have h := (queryCount_oracleHash (leanXmss.Generic.thInput parameter fields payload)).bind
    (f := fun output => (pure (leanXmss.HashSig.truncateHash output) : OracleComp HashSpec leanXmss.HashSig.Digest))
    fun _ => QueryCount.pure _
  exact h.total

theorem total_realChainWalk (parameter : PublicParameter)
    (key : leanXmss.Generic.LeafIndex) (chain : ChainIndex) (start steps : Nat)
    (hsteps : start + steps ≤ chainLength - 1) (value : Digest) :
    IsTotalQueryBound (leanXmss.Generic.Verification.chainWalkWithHash parameter key chain start steps value :
      RH leanXmss.HashSig.Digest) 3 :=
  (queryCount_realChainWalk parameter key chain start steps hsteps value).total.mono (by
    simp only [chainLength, winternitzBits] at hsteps; omega)

theorem total_chains {f : leanXmss.Generic.ChainIndex → RH leanXmss.HashSig.Digest} (h : ∀ chain, IsTotalQueryBound (f chain) 3) :
    IsTotalQueryBound (leanXmss.HashSig.OverPermutation.sequenceFin f) 216 := by
  rw [sequenceFin_eq]
  exact total_sequenceFin 3 f h

/-- The hash calls of a real one-time signature: the trials, then the secrets and chains. -/
theorem total_otsSignFrom (parameter : PublicParameter) (key : leanXmss.Generic.LeafIndex)
    (seed : MasterSeed) (message : leanXmss.HashSig.Message) (base : leanXmss.HashSig.Randomizer) :
    ∀ attempts trial, IsTotalQueryBound (leanXmss.Generic.KeyGenerationAndSigning.otsSignFromWithHash parameter
      key seed message base attempts trial : RH _) (attempts + 288)
  | 0, _ => tpure _ _
  | attempts + 1, trial => by
      rw [leanXmss.Generic.KeyGenerationAndSigning.otsSignFromWithHash]
      refine tbind (total_thWithHash _ _ _) (b := attempts + 288) (fun digest => ?_) (by omega)
      split
      · refine tbind (queryCount_otsSecrets parameter key seed).total (b := 216) (fun secrets => ?_)
          (by omega)
        refine tbind (total_chains fun chain => total_realChainWalk _ _ _ 0 _ ?_ _) (b := 0)
          (fun _ => tpure _ _) le_rfl
        have := (‹leanXmss.Generic.Encoding› chain).isLt
        simp only [leanXmss.HashSig.chainLength, leanXmss.HashSig.winternitzBits, chainLength, winternitzBits] at this ⊢
        omega
      · exact total_otsSignFrom parameter key seed message base attempts (trial + 1)

theorem nodeQueries_le {level : Nat} (h : level ≤ 32) : nodeQueries level ≤ nodeQueries 32 := by
  have hp : 2 ^ level ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h
  have h1 : 1 ≤ 2 ^ level := Nat.one_le_two_pow
  simp only [nodeQueries]
  have := Nat.mul_le_mul_right (72 + 216 + 1) hp
  omega

theorem total_treeNode (parameter : PublicParameter) (seed : MasterSeed) :
    ∀ (level node : Nat), level ≤ 32 →
    IsTotalQueryBound (leanXmss.Generic.KeyGenerationAndSigning.treeNodeWithHash parameter seed level node :
      RH leanXmss.HashSig.Digest) (nodeQueries 32) := fun level node h =>
  (queryCount_realTreeNode parameter seed level node).total.mono (nodeQueries_le h)

theorem total_treePath (parameter : PublicParameter) (seed : MasterSeed)
    (key : leanXmss.Generic.LeafIndex) :
    IsTotalQueryBound (leanXmss.Generic.KeyGenerationAndSigning.treePathWithHash parameter seed key :
      RH (Fin leanXmss.Generic.logLifetime → leanXmss.HashSig.Digest)) (32 * nodeQueries 32) := by
  unfold leanXmss.Generic.KeyGenerationAndSigning.treePathWithHash
  rw [sequenceFin_eq]
  refine (total_sequenceFin (nodeQueries 32) _ fun level =>
    total_treeNode _ _ _ _ (by have := level.isLt; simp only [leanXmss.Generic.logLifetime] at this; omega)).mono ?_
  simp only [leanXmss.Generic.logLifetime, le_refl]

/-- A real signature: the randomizer, the trials, the chains and the path. -/
def realSignCalls : Nat := 1 + (2 ^ 32 + 288) + 32 * nodeQueries 32

theorem total_signWithHash (secretKey : leanXmss.Generic.SchemeSeedKey) (index : leanXmss.Generic.LeafIndex)
    (message : leanXmss.HashSig.Message) :
    IsTotalQueryBound (leanXmss.Generic.KeyGenerationAndSigning.signWithHash secretKey index message :
      RH (Option leanXmss.Generic.Signature)) realSignCalls := by
  unfold leanXmss.Generic.KeyGenerationAndSigning.signWithHash leanXmss.Generic.KeyGenerationAndSigning.otsSignWithHash
  rw [bind_assoc]
  refine tbind (total_thWithHash _ _ _) (b := (2 ^ 32 + 288) + 32 * nodeQueries 32) (fun base => ?_)
    (by simp only [realSignCalls]; omega)
  refine tbind (total_otsSignFrom _ _ _ _ _ _ _) (b := 32 * nodeQueries 32) (fun result => ?_) le_rfl
  split
  · exact tbind (total_treePath _ _ _) (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

theorem queryCount_keygen (keySeed : MasterSeed) :
    QueryCount (leanXmss.Generic.KeyGenerationAndSigning.keygenFromSeedWithHash keySeed : RH _) keygenQueries := by
  rw [keygenFromSeed_eq, show keygenQueries = 1 + (keygenQueries - 1) by decide]
  have h := (queryCount_oracleHash (leanXmss.Generic.seedTag ++ leanXmss.HashSig.littleEndianBytes 32 keySeed)).bind
    (f := realKeygen) fun seed => queryCount_realKeygen seed
  exact h

/-! ## Verification -/

theorem total_treeFold (parameter : PublicParameter) (key : leanXmss.Generic.LeafIndex)
    (path : Fin leanXmss.Generic.logLifetime → leanXmss.HashSig.Digest) :
    ∀ (levels : Nat) (value : leanXmss.HashSig.Digest),
      IsTotalQueryBound (leanXmss.Generic.Verification.treeFoldWithHash parameter key path levels value :
        RH leanXmss.HashSig.Digest) levels
  | 0, _ => tpure _ _
  | levels + 1, value => by
      rw [leanXmss.Generic.Verification.treeFold_eq_succ]
      refine tbind (total_treeFold parameter key path levels value) (b := 1) (fun current => ?_) le_rfl
      dsimp only
      split <;> exact (queryCount_realHash _ _ _).total

theorem total_otsLeaf (parameter : PublicParameter) (key : leanXmss.Generic.LeafIndex)
    (message : leanXmss.HashSig.Message) (randomness : leanXmss.HashSig.Randomizer)
    (values : leanXmss.Generic.ChainIndex → leanXmss.HashSig.Digest) :
    IsTotalQueryBound (leanXmss.Generic.Verification.otsLeafWithHash parameter key message randomness values :
      RH (Option leanXmss.HashSig.Digest)) (1 + (216 + 1)) := by
  unfold leanXmss.Generic.Verification.otsLeafWithHash
  refine tbind (queryCount_realHash _ _ _).total (b := 216 + 1) (fun digest => ?_) le_rfl
  split
  · refine tbind (total_chains fun chain => total_realChainWalk _ _ _ _ _ ?_ _) (b := 1)
      (fun endpoints => ?_) le_rfl
    · have := (‹leanXmss.Generic.Encoding› chain).isLt
      simp only [leanXmss.HashSig.chainLength, leanXmss.HashSig.winternitzBits, chainLength, winternitzBits] at this ⊢
      omega
    · exact tbind (queryCount_realHash _ _ _).total (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

/-- Verification: the digest, the chains, the leaf and the path. -/
def realVerifyCalls : Nat := 1 + (216 + 1) + 32

theorem total_verifyWithHash (publicKey : leanXmss.HashSig.PublicKey) (message : leanXmss.HashSig.Message)
    (signature : leanXmss.Generic.Signature) :
    IsTotalQueryBound (leanXmss.Generic.Verification.verifyWithHash publicKey message signature : RH Bool)
      realVerifyCalls := by
  unfold leanXmss.Generic.Verification.verifyWithHash
  refine tbind (total_otsLeaf _ _ _ _ _) (b := 32) (fun leaf => ?_) le_rfl
  split
  · refine tbind ((total_treeFold _ _ _ _ _).mono (show leanXmss.Generic.logLifetime ≤ 32 by
      simp only [leanXmss.Generic.logLifetime, le_refl])) (b := 0) (fun _ => tpure _ _) le_rfl
  · exact tpure _ _

/-! ## The real game -/

theorem realOwn_iff (t : (leanXmss.Generic.OracleWorld + leanXmss.Generic.SigningOracleSpec).Domain) :
    (t matches .inl (.inr _)) = true ↔ OnWorld IsWorldHashQuery t := by
  rcases t with (_ | _) | _ <;> simp [OnWorld, IsWorldHashQuery]

theorem real_forward_bound (t : leanXmss.Generic.OracleWorld.Domain) :
    IsQueryBoundP ((QueryImpl.ofLift leanXmss.Generic.OracleWorld (WriterT (QueryLog leanXmss.Generic.SigningOracleSpec)
      (OracleComp leanXmss.Generic.OracleWorld))) t).run IsWorldHashQuery (if IsWorldHashQuery t then 1 else 0) := by
  change IsQueryBoundP ((fun a => (a, (∅ : QueryLog leanXmss.Generic.SigningOracleSpec))) <$>
    (liftM (leanXmss.Generic.OracleWorld.query t) : OracleComp leanXmss.Generic.OracleWorld _)) IsWorldHashQuery _
  rw [isQueryBoundP_map_iff, ← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
  refine ⟨?_, fun _ => isQueryBoundP_pure _ _ _⟩
  by_cases h : IsWorldHashQuery t <;> simp [h]

theorem real_signing_bound (secretKey : leanXmss.Generic.SchemeSeedKey) (request : leanXmss.Generic.SigningRequest) :
    IsQueryBoundP (leanXmss.Generic.Security.signingOracle secretKey request).run IsWorldHashQuery realSignCalls := by
  simp only [leanXmss.Generic.Security.signingOracle, QueryImpl.withLogging_apply]
  simp [WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell]
  exact isQueryBoundP_liftM_of_total _ _ (total_signWithHash _ _ _)

/-- The real game's hash calls: key generation, the adversary's own, its requests' and verification. -/
theorem realGame_bound (adversary : leanXmss.Generic.Security.Adversary) (q s : Nat)
    (hadv : leanXmss.Generic.Security.AdversaryHashQueryBound adversary q)
    (hsign : leanXmss.Generic.Security.SigningRequestBound adversary s) :
    IsQueryBoundP (leanXmss.Generic.Security.gameCore adversary : OracleComp OracleWorld Bool) IsWorldHashQuery
      (keygenQueries + (q + s * realSignCalls) + realVerifyCalls) := by
  unfold leanXmss.Generic.Security.gameCore
  rw [show keygenQueries + (q + s * realSignCalls) + realVerifyCalls =
    0 + (keygenQueries + ((q + s * realSignCalls) + (realVerifyCalls + 0))) by omega]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_probComp _ _) fun seed _ => ?_
  refine isQueryBoundP_bind (isQueryBoundP_liftM_of_total _ _ (queryCount_keygen seed).total) fun keys _ => ?_
  obtain ⟨publicKey, secretKey⟩ := keys
  refine isQueryBoundP_bind (isQueryBoundP_simulateQ_writer_run IsWorldHashQuery _ realSignCalls
    real_forward_bound (real_signing_bound secretKey) _ q s
    ((isQueryBoundP_congr_pred realOwn_iff).mp (hadv _))
    ((isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> simp [OnSecond]).mp (hsign _)))
    fun result _ => ?_
  obtain ⟨forgery, log⟩ := result
  exact isQueryBoundP_bind (isQueryBoundP_liftM_of_total _ _ (total_verifyWithHash _ _ _)) fun _ _ =>
    isQueryBoundP_pure _ _ _

theorem realGame_hasHashQueryBound (adversary : leanXmss.Generic.Security.Adversary) (q s : Nat)
    (hadv : leanXmss.Generic.Security.AdversaryHashQueryBound adversary q)
    (hsign : leanXmss.Generic.Security.SigningRequestBound adversary s) :
    leanXmss.Generic.Security.HasHashQueryBound adversary (keygenQueries + (q + s * realSignCalls) + realVerifyCalls) := by
  intro result hresult
  have h := hashQueryBound_of_isQueryBoundP _ _ (realGame_bound adversary q s hadv hsign) ∅
  simp only [HashQueryBound, simulateQ_countHashQueries] at h
  exact h result hresult

end leanXmss.Security.Bridge
end

end
