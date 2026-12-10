module

public import Proof.Classification.OutcomeClassification

section

@[expose] public section

/-!
# The detailed game's final cache replays its key and its verdict

In every execution of `detailedGameWithCache` the final cache replays the public key
(`capped_detailed_execution_key_consistent`) and the verdict
(`capped_detailed_execution_verification_consistent`).
Given the same for the returned signatures, the execution is `ConcreteOutcomeConsistent`
(`capped_detailed_execution_consistent_of_signing`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

/-- **The verifier's run in a detailed game's execution**: from the adversary's cache, the
verifier's run on the forgery returns the execution's verdict and its final cache. -/
theorem capped_detailed_execution_verify_mem
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    ∃ adversaryCache : QueryCache HashSpec, (execution.1.verified, execution.2) ∈ support
      ((simulateQ randomOracle (Concrete.verify execution.1.publicKey execution.1.forgery.leafIndex
        execution.1.forgery.message execution.1.forgery.signature : OracleComp HashSpec Bool)).run
          adversaryCache) := by
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hout⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
  subst execution
  have hroute :
      simulateQ romImpl
          (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message
            forgery.signature) =
        simulateQ randomOracle
          (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
            OracleComp HashSpec Bool) := by
    simp only [Concrete.scheme, romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)
  rw [hroute] at hverify
  exact ⟨adversaryCache, hverify⟩

theorem capped_detailed_execution_verification_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    execution.1.verified = Concrete.verifyFromCache execution.2 execution.1.publicKey
      execution.1.forgery.leafIndex execution.1.forgery.message execution.1.forgery.signature :=
  let ⟨adversaryCache, hverify⟩ := capped_detailed_execution_verify_mem adversary execution hmem
  (Concrete.CacheReplay.verifyFromCache_eq_of_mem_support _ _ _ _ adversaryCache _ _ hverify).symm

theorem Concrete.CacheReplay.eval_honestKeygen (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    evalWithAnswerFn (Concrete.CacheReplay.answerFn cache)
      (Concrete.honestKeygen parameter secret : OracleComp HashSpec _) =
      Concrete.CacheReplay.treeNode cache parameter secret treeHeight Concrete.rootNode := by
  simp [Concrete.honestKeygen]

/-- Key generation's honest computation, replayed in the final cache, gives the root. -/
theorem capped_detailed_execution_keygen_eval
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    execution.1.publicKey.parameter = execution.1.secretKey.parameter ∧
      evalWithAnswerFn (Concrete.CacheReplay.answerFn execution.2)
        (Concrete.honestKeygen execution.1.secretKey.parameter execution.1.secretKey.chainStart :
          OracleComp HashSpec _) =
        execution.1.publicKey.root ∧
      execution.1.secretKey.root = execution.1.publicKey.root := by
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, hkeygen, hrest⟩ := hmem
  have hkeyCacheLe : keyCache ≤ execution.2 :=
    xmssRom_cache_le _ keyCache execution hrest
  simp only [Concrete.scheme] at hkeygen
  unfold Concrete.precomputedKeygen at hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨parameter, parameterCache⟩, _hparameter, hkeygen⟩ := hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨secret, secretCache⟩, _hsecret, hkeygen⟩ := hkeygen
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hkeygen
  obtain ⟨⟨treeResult, rootCache⟩, hroot, hout⟩ := hkeygen
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
  cases hout
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, _hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfinal
  cases hfinal
  let honest : OracleComp HashSpec Digest := Concrete.honestKeygen parameter secret
  have hroute :
      simulateQ romImpl (liftM honest.withQueryLog) = simulateQ randomOracle honest.withQueryLog := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest.withQueryLog
  rw [hroute] at hroot
  have hroot' : (treeResult.1, keyCache) ∈ support
      ((simulateQ randomOracle honest).run secretCache) := by
    rw [← withQueryLog_cache_projection, support_map]
    exact ⟨(treeResult, keyCache), hroot, rfl⟩
  refine ⟨rfl, ?_, rfl⟩
  exact Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support honest secretCache
    keyCache finalCache treeResult.1 hroot' hkeyCacheLe

theorem capped_detailed_execution_key_components_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    execution.1.publicKey.parameter = execution.1.secretKey.parameter ∧
      execution.1.publicKey.root = Concrete.CacheReplay.treeNode execution.2
        execution.1.secretKey.parameter execution.1.secretKey.chainStart treeHeight
        Concrete.rootNode := by
  obtain ⟨hparameter, heval, -⟩ :=
    capped_detailed_execution_keygen_eval adversary execution hmem
  rw [Concrete.CacheReplay.eval_honestKeygen] at heval
  exact ⟨hparameter, heval.symm⟩

theorem capped_detailed_execution_key_consistent
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary)) :
    execution.1.publicKey =
      Concrete.CacheReplay.publicKeyFromCache execution.2 execution.1.secretKey := by
  obtain ⟨hparameter, hroot⟩ :=
    capped_detailed_execution_key_components_consistent adversary execution hmem
  cases hpublicKey : execution.1.publicKey with
  | mk root parameter =>
      simp only [hpublicKey] at hparameter hroot ⊢
      subst parameter
      exact Concrete.CacheReplay.publicKey_eq_publicKeyFromCache execution.2
        execution.1.secretKey root hroot

theorem capped_detailed_execution_consistent_of_signing
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary))
    (hsigning : ∀ request signature,
      SigningTranscript.Returned execution.1.signingLog request signature →
      ∃ encoding,
        TargetSum.decodeDigest
          (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter execution.1.secretKey.root request.leafIndex (request.message, signature.randomness)) = some encoding ∧
        signature = Concrete.CacheReplay.signWithEncoding execution.2 execution.1.secretKey
          request.leafIndex signature.randomness encoding) :
    ConcreteOutcomeConsistent execution.2 execution.1 :=
  ⟨capped_detailed_execution_key_consistent adversary execution hmem,
    (capped_detailed_execution_keygen_eval adversary execution hmem).2.2,
    capped_detailed_execution_verification_consistent adversary execution hmem, hsigning⟩

end leanXMSS.Security
end

end
