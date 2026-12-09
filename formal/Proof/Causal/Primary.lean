module

public import Proof.Causal.Coverage
public import Proof.Replay.VerifyChains
public import Proof.Keygen.Precomputed
public import Proof.FirstLane.FreshQuery

section

@[expose] public section

/-!
# What a winning forgery hits

A winning forgery whose chain value is the hidden honest value at a coordinate no returned
signature revealed makes the public trace, followed by the forgery's probes
(`globalForgeryPrimaryProbeTrace`), hit (`sourceGlobal_origin_implies_right_publicObservedHit`).
The forgery probes only its chains at the top digit, at most `forgeryProbeCount` of them. On any
other chain the verifier hashes the forged value (`globalHighMonitoredDetailedExecution_support_verify`),
and every chain input the causal cache holds was probed with its value or sits at a revealed
coordinate (`globalHighMonitoredDetailedExecution_support_chainProbed`).
-/

open OracleComp OracleSpec

namespace leanXmss.Security.CappedChain

/-! ## Cached chain inputs were probed -/

/-- Every chain input the causal cache holds was probed with its value, or its coordinate is
revealed. -/
def GlobalCachedChainInputsProbed (parameter : PublicParameter)
    (state : GlobalMonitoredCausalState) : Prop :=
  ∀ input index target, globalChainInputProbe? parameter input = some (index, target) →
    (state.causal.cache input).isSome →
      RevealProbeOracleSimulation.ObservedAction.probe index target ∈ state.trace ∨
        (state.causal.revealed index).isSome

/-- A causal step keeps every reveal, and each chain input it newly caches is probed with its value
or sits at a revealed coordinate. -/
def GlobalCausalChainStep {α : Type _} (parameter : PublicParameter)
    (state : GlobalCausalHashState)
    (result : (α × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  (∀ index, (state.revealed index).isSome → (result.1.2.revealed index).isSome) ∧
    ∀ input index target, globalChainInputProbe? parameter input = some (index, target) →
      (result.1.2.cache input).isSome →
        (state.cache input).isSome ∨
          RevealProbeOracleSimulation.ObservedAction.probe index target ∈ result.2 ∨
            (result.1.2.revealed index).isSome

theorem GlobalCausalChainStep.append {α β : Type _} {parameter : PublicParameter}
    {state : GlobalCausalHashState}
    {first : (α × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex}
    {second : (β × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex}
    (hfirst : GlobalCausalChainStep parameter state first)
    (hsecond : GlobalCausalChainStep parameter first.1.2 second) :
    GlobalCausalChainStep parameter state (second.1, first.2 ++ second.2) := by
  refine ⟨fun index h => hsecond.1 index (hfirst.1 index h), ?_⟩
  intro input index target hinput hcached
  rcases hsecond.2 input index target hinput hcached with hmiddle | hprobe | hrevealed
  · rcases hfirst.2 input index target hinput hmiddle with hold | hprobe | hrevealed
    · exact Or.inl hold
    · exact Or.inr (Or.inl (List.mem_append_left _ hprobe))
    · exact Or.inr (Or.inr (hsecond.1 index hrevealed))
  · exact Or.inr (Or.inl (List.mem_append_right _ hprobe))
  · exact Or.inr (Or.inr hrevealed)

theorem GlobalCausalChainStep.of_cacheQuery {α : Type _} {parameter : PublicParameter}
    {state : GlobalCausalHashState} {input : HashInput} {output : HashOutput}
    {result : (α × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex}
    (hcache : result.1.2.cache = state.cache.cacheQuery input output)
    (hrevealed : ∀ index, (state.revealed index).isSome →
      (result.1.2.revealed index).isSome)
    (hinput : ∀ index target,
      globalChainInputProbe? parameter input = some (index, target) →
      state.cache input = none →
        RevealProbeOracleSimulation.ObservedAction.probe index target ∈ result.2 ∨
          (result.1.2.revealed index).isSome) :
    GlobalCausalChainStep parameter state result := by
  refine ⟨hrevealed, fun candidate index target hcandidate hcached => ?_⟩
  by_cases heq : candidate = input
  · subst candidate
    cases hold : state.cache input with
    | some _ => exact Or.inl rfl
    | none => exact Or.inr (hinput index target hcandidate hold)
  · left
    rw [hcache, QueryCache.cacheQuery_of_ne _ _ heq] at hcached
    exact hcached

theorem GlobalCachedChainInputsProbed.monitored {α : Type _} {parameter : PublicParameter}
    {state : GlobalMonitoredCausalState}
    (hprobed : GlobalCachedChainInputsProbed parameter state)
    {result : (α × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex}
    (hstep : GlobalCausalChainStep parameter state.causal result) :
    GlobalCachedChainInputsProbed parameter (globalMonitoredCausalResult state result).2 := by
  intro input index target hinput hcached
  rcases hstep.2 input index target hinput hcached with hold | hprobe | hrevealed
  · rcases hprobed input index target hinput hold with hprobe | hrevealed
    · exact Or.inl (List.mem_append_left _ hprobe)
    · exact Or.inr (hstep.1 index hrevealed)
  · exact Or.inl (List.mem_append_right _ hprobe)
  · exact Or.inr hrevealed

theorem globalChainInputProbe?_digit_succ_lt {parameter : PublicParameter} {input : HashInput}
    {index : GlobalChainValueIndex} {target : Digest}
    (hinput : globalChainInputProbe? parameter input = some (index, target)) :
    index.2.2.val + 1 < chainLength := by
  obtain ⟨step, _, hdigit⟩ :=
    (globalChainInputProbe?_eq_some_iff parameter input index target).1 hinput
  rw [hdigit]
  have hstep := step.isLt
  simp only [chainStepDigit]
  omega

/-- An uncached chain input is probed with its value unless its coordinate is revealed. -/
theorem globalFilteredCausalAttackerHashPlan_of_chainInput
    (secretKey : SecretKey) (input : HashInput) (state : GlobalCausalHashState)
    {index : GlobalChainValueIndex} {target : Digest}
    (hinput : globalChainInputProbe? secretKey.parameter input = some (index, target))
    (hcache : state.cache input = none) :
    globalFilteredCausalAttackerHashPlan secretKey input state = .probeThenFresh index target ∨
      (state.revealed index).isSome := by
  unfold globalFilteredCausalAttackerHashPlan
  simp only [hcache, hinput]
  cases hrevealed : state.revealed index with
  | some value => exact Or.inr rfl
  | none =>
      left
      simp [globalFilteredCausalUncachedAttackerHashPlan, hrevealed,
        globalChainInputProbe?_digit_succ_lt hinput]

theorem globalFilteredCausalAttackerHashPlan_cached_cache
    (secretKey : SecretKey) (input : HashInput) (state : GlobalCausalHashState)
    {output : HashOutput}
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state = .cached output) :
    state.cache input = some output := by
  unfold globalFilteredCausalAttackerHashPlan at hplan
  cases hcache : state.cache input with
  | some cached =>
      simp only [hcache] at hplan
      cases hplan
      rfl
  | none =>
      simp only [hcache] at hplan
      generalize hprobe : globalChainInputProbe? secretKey.parameter input = probe at hplan
      rcases probe with _ | ⟨index, target⟩
      · simp only [globalFilteredCausalUncachedAttackerHashPlan,
          globalFilteredCausalLeafHashPlan] at hplan
        split at hplan
        · cases hplan
        · split at hplan
          · cases hplan
          · split at hplan
            · split at hplan <;> cases hplan
            · cases hplan
      · simp only [globalFilteredCausalUncachedAttackerHashPlan] at hplan
        split at hplan
        · split at hplan
          · split at hplan <;> cases hplan
          · cases hplan
        · split at hplan <;> cases hplan

theorem simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_chainStep
    (table : GlobalChainValueIndex → Digest) (high : GlobalChainValueIndex → Residual)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    GlobalCausalChainStep secretKey.parameter state result := by
  have hcases : ∀ {index : GlobalChainValueIndex} {target : Digest},
      globalChainInputProbe? secretKey.parameter input = some (index, target) →
      state.cache input = none →
      globalFilteredCausalAttackerHashPlan secretKey input state = .probeThenFresh index target ∨
        (state.revealed index).isSome :=
    fun hinput hcache =>
      globalFilteredCausalAttackerHashPlan_of_chainInput secretKey input state hinput hcache
  generalize hplan : globalFilteredCausalAttackerHashPlan secretKey input state = plan at hcases
  cases plan with
  | cached output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      refine ⟨fun index h => by simpa [globalCausalRecordedState_revealed] using h, ?_⟩
      intro candidate index target _ hcached
      left
      simpa [globalCausalRecordedState_cache] using hcached
  | redirect output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      apply GlobalCausalChainStep.of_cacheQuery (input := input) (output := output)
      · simp [globalFilteredCausalRedirectResultState, globalCausalRecordedState_cache]
      · intro index h
        simpa using h
      · intro index target hinput hnone
        rcases hcases hinput hnone with hplan' | hrevealed
        · cases hplan'
        · exact Or.inr (by simpa using hrevealed)
  | fresh =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
        simulate_eagerTrace_globalCausalHashQuery, support_map] at hresult
      obtain ⟨sample, hsample, rfl⟩ := hresult
      apply GlobalCausalChainStep.of_cacheQuery (input := input) (output := sample.1)
      · simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_cache] using
          randomOracle_query_result_cache_eq_cacheQuery input
            (globalCausalRecordedState secretKey input state).cache sample.2 sample.1 hsample
      · intro index h
        simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_revealed] using h
      · intro index target hinput hnone
        rcases hcases hinput hnone with hplan' | hrevealed
        · cases hplan'
        · exact Or.inr (by
            simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_revealed]
              using hrevealed)
  | reveal revealed =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
        simulate_eagerTrace_globalCausalRevealHashQueryFromHigh] at hresult
      simp only [support_pure, Set.mem_singleton_iff] at hresult
      subst result
      have hkeep : ∀ index, (state.revealed index).isSome →
          ((Function.update state.revealed revealed (some (table revealed))) index).isSome := by
        intro index h
        by_cases heq : index = revealed
        · subst index
          simp
        · simpa [Function.update_of_ne heq] using h
      apply GlobalCausalChainStep.of_cacheQuery (input := input)
      · rfl
      · exact hkeep
      · intro index target hinput hnone
        rcases hcases hinput hnone with hplan' | hrevealed
        · cases hplan'
        · exact Or.inr (hkeep index hrevealed)
  | probeThenFresh index target =>
      rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
        table high secretKey input state index target hplan, support_map]
        at hresult
      obtain ⟨sample, hsample, rfl⟩ := hresult
      apply GlobalCausalChainStep.of_cacheQuery (input := input) (output := sample.1)
      · simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_cache] using
          randomOracle_query_result_cache_eq_cacheQuery input state.cache sample.2 sample.1
            hsample
      · intro candidate h
        simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_revealed] using h
      · intro candidate candidateTarget hinput hnone
        rcases hcases hinput hnone with hplan' | hrevealed
        · cases hplan'
          exact Or.inl (by simp)
        · exact Or.inr (by
            simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_revealed]
              using hrevealed)

theorem globalSignatureRevealResult_revealed_isSome
    (table : GlobalChainValueIndex → Digest) (key : ChainKey) (encoding : ChainIndex → Digit)
    (chains : List ChainIndex) (signature : Signature) (state : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (hrevealed : (state.revealed index).isSome) :
    ((globalSignatureRevealResult table key encoding chains signature state).2.revealed
      index).isSome := by
  induction chains generalizing signature state with
  | nil => exact hrevealed
  | cons chain chains ih =>
      apply ih
      by_cases heq : index = (chain, key, encoding chain)
      · subst heq
        simp [GlobalCausalHashState.recordReveal]
      · simpa [GlobalCausalHashState.recordReveal, Function.update_of_ne heq] using hrevealed

theorem simulate_eagerTrace_globalFilteredCausalSigningAttempt_chainStep
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (randomness : Randomness) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningAttempt keyView request randomness state)).run)) :
    GlobalCausalChainStep keyView.secretKey.parameter state result := by
  unfold globalFilteredCausalSigningAttempt at hresult
  rw [simulateQ_bind, WriterT.run_bind',
    RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp,
    mem_support_bind_iff] at hresult
  obtain ⟨encodedTrace, hencodedTrace, hresult⟩ := hresult
  rw [support_map] at hencodedTrace
  obtain ⟨encoded, hencoded, rfl⟩ := hencodedTrace
  simp only [List.nil_append] at hresult
  let encodingInput := Concrete.CacheView.encodingInput keyView.secretKey.parameter keyView.secretKey.root
    request.leafIndex (request.message, randomness)
  have hmapped : encoded ∈ support
      ((fun result : HashOutput × QueryCache HashSpec =>
        (truncateHash result.1, result.2)) <$>
          (randomOracle encodingInput).run state.cache) := by
    simpa [encodingInput, Concrete.encodingHash, Concrete.tweakableHash,
      Concrete.oracleHash, Concrete.CacheView.encodingInput,
      map_eq_bind_pure_comp] using hencoded
  rw [support_map] at hmapped
  obtain ⟨query, hquery, hencodedEq⟩ := hmapped
  have hencodedCache : encoded.2 = state.cache.cacheQuery encodingInput query.1 := by
    rw [← hencodedEq]
    exact randomOracle_query_result_cache_eq_cacheQuery encodingInput state.cache query.2
      query.1 hquery
  have hold : ∀ cache : QueryCache HashSpec, cache = encoded.2 →
      ∀ input index target,
        globalChainInputProbe? keyView.secretKey.parameter input = some (index, target) →
        (cache input).isSome → (state.cache input).isSome := by
    intro cache hcache input index target hinput hcached
    subst hcache
    rw [hencodedCache] at hcached
    by_cases heq : input = encodingInput
    · subst heq
      simp [encodingInput] at hinput
    · rwa [QueryCache.cacheQuery_of_ne _ _ heq] at hcached
  cases hdecode : TargetSum.decodeDigest encoded.1 with
  | none =>
      simp only [hdecode, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      exact ⟨fun index h => h, fun input index target hinput hcached =>
        Or.inl (hold _ rfl input index target hinput hcached)⟩
  | some encoding =>
      rw [hdecode, simulateQ_bind, WriterT.run_bind',
        simulate_eagerTrace_revealGlobalSignature] at hresult
      simp only [pure_bind, simulateQ_pure, WriterT.run_pure] at hresult
      subst result
      refine ⟨fun index h => ?_, fun input index target hinput hcached =>
        Or.inl (hold _ ?_ input index target hinput hcached)⟩
      · exact globalSignatureRevealResult_revealed_isSome table _ _ _ _ _ index h
      · simp [globalSignatureFullRevealResult_cache]

theorem simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_chainStep
    (attempts trial : Nat) (base : Randomness) (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSignBoundedAttempts keyView request base attempts trial
          state)).run)) :
    GlobalCausalChainStep keyView.secretKey.parameter state result := by
  induction attempts generalizing trial state result with
  | zero =>
      simp only [globalFilteredCausalSignBoundedAttempts, simulateQ_pure,
        WriterT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨fun _ h => h, fun _ _ _ _ hcached => Or.inl hcached⟩
  | succ attempts ih =>
      rw [simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_succ,
        mem_support_bind_iff] at hresult
      obtain ⟨attemptResult, hattempt, hcontinuation⟩ := hresult
      have hfirst :=
        simulate_eagerTrace_globalFilteredCausalSigningAttempt_chainStep
          table keyView request _ state attemptResult hattempt
      cases hoption : attemptResult.1.1 with
      | some signature =>
          unfold globalFilteredCausalSignTraceContinuation at hcontinuation
          rw [hoption] at hcontinuation
          simp only [support_pure, Set.mem_singleton_iff] at hcontinuation
          subst result
          exact hfirst
      | none =>
          unfold globalFilteredCausalSignTraceContinuation at hcontinuation
          rw [hoption, support_map] at hcontinuation
          obtain ⟨rest, hrest, rfl⟩ := hcontinuation
          exact hfirst.append (ih (trial + 1) attemptResult.1.2 rest hrest)

theorem simulate_eagerTrace_globalFilteredCausalSigningQuery_chainStep
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView)
    (request : SignRequest) (state : GlobalCausalHashState)
    (result : (Option Signature × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        (globalFilteredCausalSigningQuery keyView request state)).run)) :
    GlobalCausalChainStep keyView.secretKey.parameter state result := by
  obtain ⟨base, hattempt⟩ := mem_support_globalFilteredCausalSigningQuery hresult
  exact simulate_eagerTrace_globalFilteredCausalSignBoundedAttempts_chainStep
    signingAttemptLimit 0 base table keyView request state result hattempt

theorem globalHighMonitoredBaseMappedAdversaryImpl_support_chainProbed
    (right : KeygenViewWithBaseHigh)
    (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalMonitoredCausalState)
    (hprobed : GlobalCachedChainInputsProbed right.1.1.secretKey.parameter state)
    (result : (OracleWorld + SigningSpec).Range input × GlobalMonitoredCausalState)
    (hresult : result ∈ support
      ((globalHighMonitoredBaseMappedAdversaryImpl right input).run state)) :
    GlobalCachedChainInputsProbed right.1.1.secretKey.parameter result.2 := by
  rcases input with (n | hashInput) | request
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    rw [monitorGlobalCausalTrace_run, support_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := hresult
    apply hprobed.monitored
    have hstate :=
      simulate_eagerTrace_globalCausalUniformImpl_support_state_trace
        right.1.2 n state.causal raw hraw
    refine ⟨fun index h => by rw [hstate.1]; exact h, ?_⟩
    intro input index target _ hcached
    left
    rw [hstate.1] at hcached
    exact hcached
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    rw [monitorGlobalCausalTrace_run, support_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := hresult
    exact hprobed.monitored
      (simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_chainStep
        right.1.2 (globalChainValueHighTableOfEdges right.2)
          right.1.1.secretKey hashInput state.causal raw hraw)
  · unfold globalHighMonitoredBaseMappedAdversaryImpl at hresult
    rw [monitorGlobalCausalTrace_run, support_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := hresult
    exact hprobed.monitored
      (simulate_eagerTrace_globalFilteredCausalSigningQuery_chainStep
        right.1.2 right.1.1 request state.causal raw hraw)

theorem globalHighMonitoredMappedAdversaryImpl_preserves_chainProbed
    (right : KeygenViewWithBaseHigh) :
    QueryImpl.PreservesInv (globalHighMonitoredMappedAdversaryImpl right)
      (fun state : GlobalMonitoredTracedState =>
        GlobalCachedChainInputsProbed right.1.1.secretKey.parameter state.1) := by
  intro input state hstate result hresult
  unfold globalHighMonitoredMappedAdversaryImpl actionTracedStateImpl at hresult
  change result ∈ support (do
    let baseResult ←
      (globalHighMonitoredBaseMappedAdversaryImpl right input).run state.1
    pure (baseResult.1,
      (baseResult.2, state.2 ++ attackerActionFragment input baseResult.1)))
    at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨baseResult, hbaseResult, hfinal⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hfinal
  subst result
  exact globalHighMonitoredBaseMappedAdversaryImpl_support_chainProbed right input state.1
    hstate baseResult hbaseResult

theorem globalHighMonitoredVerifierImpl_preserves_chainProbed
    (right : KeygenViewWithBaseHigh) :
    QueryImpl.PreservesInv (globalHighMonitoredVerifierImpl right)
      (fun state : GlobalMonitoredTracedState =>
        GlobalCachedChainInputsProbed right.1.1.secretKey.parameter state.1) := by
  intro input state hstate result hresult
  unfold globalHighMonitoredVerifierImpl at hresult
  simp only [StateT.run_mk] at hresult
  rw [support_map] at hresult
  obtain ⟨baseResult, hbaseResult, rfl⟩ := hresult
  exact globalHighMonitoredBaseMappedAdversaryImpl_support_chainProbed right (.inl input)
    state.1 hstate baseResult hbaseResult

theorem globalCachedChainInputsProbed_initial (view : ProgrammedGlobalChainKeygenView) :
    GlobalCachedChainInputsProbed view.secretKey.parameter
      ⟨globalFilteredCausalKeygenState view, []⟩ := by
  classical
  intro input index target hinput hcached
  exfalso
  by_cases hmerkle : MerkleHashInput view.secretKey.parameter input
  · obtain ⟨domain, hretained, haddress⟩ := hmerkle
    have hnone : globalChainInputProbe? view.secretKey.parameter input = none := by
      apply globalChainInputProbe?_eq_none_of_atHashAddress _ domain input haddress
      intro key chain step hdomain
      rw [← hdomain] at hretained
      simp [ChainKey.chainDomain, HashDomain.Retained] at hretained
    rw [hnone] at hinput
    cases hinput
  · simp [globalFilteredCausalKeygenState, hmerkle] at hcached

/-- At the end of the monitored game every chain input the causal cache holds was probed with its
value, or its coordinate is revealed. -/
theorem globalHighMonitoredDetailedExecution_support_chainProbed
    (adversary : Adversary)
    (right : KeygenViewWithBaseHigh)
    (result : (Forgery × Bool) × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      (globalHighMonitoredDetailedExecution adversary right)) :
    GlobalCachedChainInputsProbed right.1.1.secretKey.parameter result.2.1 := by
  unfold globalHighMonitoredDetailedExecution at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨handled, hhandled, hresult⟩ := hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨verified, hverified, hresult⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hresult
  subst result
  have hhandledProbed :=
    OracleComp.simulateQ_run_preservesInv
      (globalHighMonitoredMappedAdversaryImpl right)
      (fun state : GlobalMonitoredTracedState =>
        GlobalCachedChainInputsProbed right.1.1.secretKey.parameter state.1)
      (globalHighMonitoredMappedAdversaryImpl_preserves_chainProbed right)
      (adversary.main right.1.1.publicKey)
      (⟨globalFilteredCausalKeygenState right.1.1, []⟩, [])
      (globalCachedChainInputsProbed_initial right.1.1) handled hhandled
  exact OracleComp.simulateQ_run_preservesInv
    (globalHighMonitoredVerifierImpl right)
    (fun state : GlobalMonitoredTracedState =>
      GlobalCachedChainInputsProbed right.1.1.secretKey.parameter state.1)
    (globalHighMonitoredVerifierImpl_preserves_chainProbed right)
    _ handled.2 hhandledProbed verified hverified

/-! ## The verifier's run is a random-oracle run on the causal cache -/

theorem mem_support_randomOracle_run_of_none (input : HashInput)
    (cache : QueryCache HashSpec) (hcache : cache input = none) (output : HashOutput) :
    (output, cache.cacheQuery input output) ∈ support ((randomOracle input).run cache) := by
  rw [randomOracle_run_none_eq_uniformHashOutput input cache hcache, support_map]
  exact ⟨output, by simp [uniformHashOutput], rfl⟩

theorem simulateQ_run_support_randomOracle_of_step {σ α : Type}
    (impl : QueryImpl HashSpec (StateT σ ProbComp)) (cacheOf : σ → QueryCache HashSpec)
    (hstep : ∀ input state result, result ∈ support ((impl input).run state) →
      (result.1, cacheOf result.2) ∈ support ((randomOracle input).run (cacheOf state)))
    (computation : OracleComp HashSpec α) (state : σ) (result : α × σ)
    (hresult : result ∈ support ((simulateQ impl computation).run state)) :
    (result.1, cacheOf result.2) ∈
      support ((simulateQ randomOracle computation).run (cacheOf state)) := by
  induction computation using OracleComp.inductionOn generalizing state result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hresult ⊢
      subst result
      rfl
  | query_bind input next ih =>
      simp only [simulateQ_query_bind, StateT.run_bind] at hresult ⊢
      rw [mem_support_bind_iff] at hresult ⊢
      obtain ⟨head, hhead, htail⟩ := hresult
      exact ⟨(head.1, cacheOf head.2), hstep input state head hhead,
        ih head.1 head.2 result htail⟩

theorem simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_randomOracle
    (table : GlobalChainValueIndex → Digest) (high : GlobalChainValueIndex → Residual)
    (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (result : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
        ((globalCausalAttackerHashQueryFromHigh high secretKey input).run
          state)).run)) :
    (result.1.1, result.1.2.cache) ∈ support ((randomOracle input).run state.cache) := by
  generalize hplan : globalFilteredCausalAttackerHashPlan secretKey input state = plan
  cases plan with
  | cached output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      rw [randomOracle, QueryImpl.withCaching_run_some _
        (globalFilteredCausalAttackerHashPlan_cached_cache secretKey input state hplan)]
      simp [globalCausalRecordedState_cache]
  | redirect output =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      simpa [globalFilteredCausalRedirectResultState, globalCausalRecordedState_cache] using
        mem_support_randomOracle_run_of_none input state.cache
          (globalFilteredCausalAttackerHashPlan_cache_none_of_noncached secretKey input state
            (.redirect output) hplan (by intro; simp)) output
  | fresh =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
        simulate_eagerTrace_globalCausalHashQuery, support_map] at hresult
      obtain ⟨sample, hsample, rfl⟩ := hresult
      simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_cache] using hsample
  | reveal revealed =>
      rw [globalCausalAttackerHashQueryFromHigh_run, hplan,
        simulate_eagerTrace_globalCausalRevealHashQueryFromHigh] at hresult
      simp only [support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact mem_support_randomOracle_run_of_none input state.cache
        (globalFilteredCausalAttackerHashPlan_cache_none_of_noncached secretKey input state
          (.reveal revealed) hplan (by intro; simp)) _
  | probeThenFresh index target =>
      rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
        table high secretKey input state index target hplan, support_map]
        at hresult
      obtain ⟨sample, hsample, rfl⟩ := hresult
      simpa [GlobalCausalHashState.setCache, globalCausalRecordedState_cache] using hsample

theorem simulate_globalHighMonitoredVerifier_verify_support_randomOracle
    (right : KeygenViewWithBaseHigh) (publicKey : PublicKey) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature)
    (state : GlobalMonitoredTracedState) (result : Bool × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      ((simulateQ (globalHighMonitoredVerifierImpl right)
        (Concrete.scheme.verify publicKey leafIndex message signature)).run state)) :
    (result.1, result.2.1.causal.cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)).run state.1.causal.cache) := by
  have hhash : simulateQ (globalHighMonitoredVerifierImpl right)
        (Concrete.scheme.verify publicKey leafIndex message signature) =
      simulateQ (fun hashInput => globalHighMonitoredVerifierImpl right (.inr hashInput))
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool) := by
    change simulateQ (globalHighMonitoredVerifierImpl right)
        (liftM (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)) = _
    rw [← OracleComp.liftComp_eq_liftM]
    apply QueryImpl.simulateQ_liftComp_right_eq_of_apply
    intro hashInput
    rfl
  rw [hhash] at hresult
  apply simulateQ_run_support_randomOracle_of_step _
    (fun state : GlobalMonitoredTracedState => state.1.causal.cache) _ _ state result hresult
  intro hashInput current next hnext
  unfold globalHighMonitoredVerifierImpl at hnext
  simp only [StateT.run_mk] at hnext
  rw [support_map] at hnext
  obtain ⟨baseResult, hbaseResult, rfl⟩ := hnext
  unfold globalHighMonitoredBaseMappedAdversaryImpl at hbaseResult
  rw [monitorGlobalCausalTrace_run, support_map] at hbaseResult
  obtain ⟨raw, hraw, rfl⟩ := hbaseResult
  exact simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_support_randomOracle
    right.1.2 (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey hashInput
      current.1.causal raw hraw

/-- The monitored game's verification is a random-oracle run of `Concrete.verify` ending at the
final causal cache. -/
theorem globalHighMonitoredDetailedExecution_support_verify
    (adversary : Adversary)
    (right : KeygenViewWithBaseHigh)
    (result : (Forgery × Bool) × GlobalMonitoredTracedState)
    (hresult : result ∈ support
      (globalHighMonitoredDetailedExecution adversary right)) :
    ∃ initialCache : QueryCache HashSpec,
      (result.1.2, result.2.1.causal.cache) ∈ support
        ((simulateQ randomOracle
          (Concrete.verify right.1.1.publicKey result.1.1.leafIndex result.1.1.message
            result.1.1.signature : OracleComp HashSpec Bool)).run initialCache) := by
  unfold globalHighMonitoredDetailedExecution at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨handled, _hhandled, hresult⟩ := hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨verified, hverified, hresult⟩ := hresult
  simp only [support_pure, Set.mem_singleton_iff] at hresult
  subst result
  exact ⟨_, simulate_globalHighMonitoredVerifier_verify_support_randomOracle right _ _ _ _
    handled.2 verified hverified⟩

/-! ## The forgery's probes -/

theorem globalRunObserved_eq_true_of_probe_mem_of_no_reveal
    (table : GlobalChainValueIndex → Digest)
    (state : AdaptiveRevealMonitor.State GlobalChainValueIndex)
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (index : GlobalChainValueIndex) (target : Digest)
    (hhidden : state.revealed index = none)
    (hprobe : RevealProbeOracleSimulation.ObservedAction.probe index target ∈
      trace)
    (hhit : table index = target)
    (hnoreveal : ∀ value,
      RevealProbeOracleSimulation.ObservedAction.reveal index value ∉ trace) :
    RevealProbeOracleSimulation.runObserved table state trace = true := by
  induction trace generalizing state with
  | nil => simp at hprobe
  | cons action trace ih =>
      cases action with
      | probe candidate candidateTarget =>
          rw [List.mem_cons] at hprobe
          rcases hprobe with heq | htail
          · cases heq
            rw [RevealProbeOracleSimulation.runObserved, hhidden]
            apply RevealProbeOracleSimulation.runObserved_eq_true_of_initial_tableHit
            rw [RevealProbeOracleSimulation.tableHits, decide_eq_true_eq]
            refine ⟨index, ?_⟩
            simp [AdaptiveRevealMonitor.State.addPending, hhit]
          · simp only [RevealProbeOracleSimulation.runObserved]
            cases hrevealed : state.revealed candidate with
            | some value =>
                apply ih state hhidden htail
                intro revealValue hmem
                exact hnoreveal revealValue (by simp [hmem])
            | none =>
                apply ih (state.addPending candidate candidateTarget)
                · exact hhidden
                · exact htail
                · intro revealValue hmem
                  exact hnoreveal revealValue (by simp [hmem])
      | reveal candidate value =>
          have hne : candidate ≠ index := by
            intro heq
            subst candidate
            exact hnoreveal value (by simp)
          have htail :
              RevealProbeOracleSimulation.ObservedAction.probe index target ∈
                trace := by
            simpa using hprobe
          simp only [RevealProbeOracleSimulation.runObserved]
          cases hrevealed : state.revealed candidate with
          | some previous =>
              apply ih state hhidden htail
              intro revealValue hmem
              exact hnoreveal revealValue (by simp [hmem])
          | none =>
              by_cases hearly : table candidate ∈ state.pending candidate
              · simp [hearly]
              · rw [ite_eq_right hearly]
                apply ih (state.install candidate (table candidate))
                · simpa [AdaptiveRevealMonitor.State.install,
                    Function.update_of_ne (Ne.symm hne)] using hhidden
                · exact htail
                · intro revealValue hmem
                  exact hnoreveal revealValue (by simp [hmem])

def globalHighMonitoredErasedResult
    (result : GlobalHighMonitoredProgramResult) :
    ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace) :=
  let keyView := result.1.1.1
  let execution := result.2
  ((((keyView.publicKey, keyView.secretKey), keyView.cache),
    (actionTraceOutcome keyView.publicKey keyView.secretKey
      (execution.1, execution.2.2), execution.2.1.causal.cache)),
    execution.2.2)

/-- At most this many chains of a codeword sit at the top digit: its digits sum to `targetSum`. -/
def forgeryProbeCount : Nat := targetSum / (chainLength - 1)

theorem card_topDigit_le_of_valid (encoding : Encoding) (hvalid : TargetSum.Valid encoding) :
    (Finset.univ.filter fun chain => (encoding chain).val = chainLength - 1).card ≤
      forgeryProbeCount := by
  unfold forgeryProbeCount
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc (Finset.univ.filter fun chain => (encoding chain).val = chainLength - 1).card *
        (chainLength - 1)
      = ∑ chain ∈ Finset.univ.filter (fun chain => (encoding chain).val = chainLength - 1),
          (encoding chain).val := by
        rw [Finset.sum_congr rfl (fun chain hchain => (Finset.mem_filter.1 hchain).2),
          Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ chain, (encoding chain).val :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ targetSum := by
        have hsum := hvalid
        unfold TargetSum.Valid TargetSum.sum at hsum
        exact hsum.le

theorem actionTracedForgeryEncoding_valid_or_zero
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)) :
    TargetSum.Valid (actionTracedForgeryEncoding result) ∨
      ∀ chain, (actionTracedForgeryEncoding result chain).val = 0 := by
  unfold actionTracedForgeryEncoding
  cases hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash result.1.2.2 result.1.1.1.2.parameter result.1.1.1.2.root
        result.1.2.1.forgery.leafIndex
        (result.1.2.1.forgery.message, result.1.2.1.forgery.signature.randomness)) with
  | none => exact Or.inr fun _ => rfl
  | some encoding => exact Or.inl (TargetSum.decodeDigest_eq_some_iff.1 hdecode).2

/-- The forgery's probes: its chain values on the chains at the top digit, where verification
hashes nothing. -/
noncomputable def globalForgeryPrimaryProbeTrace
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  let encoding := actionTracedForgeryEncoding result
  ((List.finRange numChains).filter fun chain =>
      (encoding chain).val = chainLength - 1).map fun chain =>
    RevealProbeOracleSimulation.ObservedAction.probe
      (chain, result.1.2.1.forgery.leafIndex, encoding chain)
      (result.1.2.1.forgery.signature.chainValue chain)

theorem globalForgeryPrimaryProbeTrace_all_probes
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace))
    (action : RevealProbeOracleSimulation.ObservedAction GlobalChainValueIndex)
    (haction : action ∈ globalForgeryPrimaryProbeTrace result) :
    ∃ index target, action = .probe index target := by
  unfold globalForgeryPrimaryProbeTrace at haction
  simp only [List.mem_map] at haction
  obtain ⟨chain, _, rfl⟩ := haction
  exact ⟨_, _, rfl⟩

theorem globalForgeryPrimaryProbeTrace_length_le
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace)) :
    (globalForgeryPrimaryProbeTrace result).length ≤ forgeryProbeCount := by
  unfold globalForgeryPrimaryProbeTrace
  rw [List.length_map]
  have hlength : ((List.finRange numChains).filter fun chain =>
        decide ((actionTracedForgeryEncoding result chain).val = chainLength - 1)).length =
      (Finset.univ.filter fun chain =>
        (actionTracedForgeryEncoding result chain).val = chainLength - 1).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange numChains).filter _)]
    congr 1
    ext chain
    simp
  rw [hlength]
  rcases actionTracedForgeryEncoding_valid_or_zero result with hvalid | hzero
  · exact card_topDigit_le_of_valid _ hvalid
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun chain _ => by
      rw [hzero chain]
      simp [chainLength, winternitzBits])]
    exact Nat.zero_le _

noncomputable def globalHighMonitoredPublicProjection
    (result : GlobalHighMonitoredProgramResult) :
    (GlobalChainValueIndex → Digest) ×
      (Unit × RevealProbeOracleSimulation.ActionTrace
        GlobalChainValueIndex) :=
  (result.1.1.2,
    ((), result.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
      (globalHighMonitoredErasedResult result)))

theorem globalForgeryPrimaryProbeTrace_mem
    (result : ((((PublicKey × SecretKey) × QueryCache HashSpec) ×
      (GameOutcome × QueryCache HashSpec)) × AttackerActionTrace))
    (chain : ChainIndex)
    (htop : (actionTracedForgeryEncoding result chain).val = chainLength - 1) :
    RevealProbeOracleSimulation.ObservedAction.probe
        (chain, result.1.2.1.forgery.leafIndex,
          actionTracedForgeryEncoding result chain)
        (result.1.2.1.forgery.signature.chainValue chain) ∈
      globalForgeryPrimaryProbeTrace result := by
  unfold globalForgeryPrimaryProbeTrace
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨chain, htop, rfl⟩

theorem sourceGlobalTracedProgram_support_keyView
    (adversary : Adversary)
    (result : SourceGlobalTracedProgramResult)
    (hresult : result ∈ support (sourceGlobalTracedProgram adversary)) :
    result.1 ∈ support trajectoryProgrammedGlobalChainKeygen := by
  unfold sourceGlobalTracedProgram at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨keyView, hkeyView, hrest⟩ := hresult
  rw [mem_support_bind_iff] at hrest
  obtain ⟨execution, _hexecution, hpure⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact hkeyView

theorem globalHighMonitoredProgram_support_info
    (adversary : Adversary)
    (result : GlobalHighMonitoredProgramResult)
    (hresult : result ∈ support (globalHighMonitoredProgram adversary)) :
    result.1.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen ∧
      result.2 ∈ support
        (globalHighMonitoredDetailedExecution adversary result.1) := by
  unfold globalHighMonitoredProgram at hresult
  rw [mem_support_bind_iff] at hresult
  obtain ⟨right, hright, hrest⟩ := hresult
  rw [mem_support_bind_iff] at hrest
  obtain ⟨execution, hexecution, hpure⟩ := hrest
  simp only [support_pure, Set.mem_singleton_iff] at hpure
  subst result
  exact ⟨coupledGlobalChainKeygenWithBaseHighFull_support_keyView right
    hright, hexecution⟩

theorem sourceGlobal_origin_implies_right_publicObservedHit
    (adversary : Adversary)
    (left : SourceGlobalTracedProgramResult)
    (right : GlobalHighMonitoredProgramResult)
    (hleftSupport : left ∈ support (sourceGlobalTracedProgram adversary))
    (hrightSupport : right ∈ support (globalHighMonitoredProgram adversary))
    (hrel : SourceGlobalHighMonitoredProgramRelation left right)
    (horigin : GlobalWinningOutcomeChainValueHasKeygenOrigin
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.1.2
      (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.1) :
    RevealProbeOracleSimulation.ObservedHit
      (globalHighMonitoredPublicProjection right) := by
  rcases hrel.2 with hgood | hbad
  · obtain ⟨chain, hchainOrigin⟩ := horigin
    obtain ⟨encoding, hdecode, hvalue⟩ :=
      winningOutcomeChainValueHasKeygenOrigin_eq_table
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.1.2
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.2
        (eraseGlobalChainKeygenView
          (sourceGlobalProgramResult left)).1.1.1.2
        (eraseGlobalChainKeygenView (sourceGlobalProgramResult left)).1.2.1
        chain hchainOrigin
    have hleftKeySupport :=
      sourceGlobalTracedProgram_support_keyView adversary left hleftSupport
    obtain ⟨hrightKeySupport, hrightExecutionSupport⟩ :=
      globalHighMonitoredProgram_support_info adversary right hrightSupport
    obtain ⟨_monitor, _hmonitor, _hagrees, _hrevealed, hcausal,
      _hretained⟩ := hgood.2.1
    have hparameter : left.1.secretKey.parameter =
        right.1.1.1.secretKey.parameter :=
      (programmedGlobal_secretKey_parameter_eq left.1 right.1 hrel.1
        hleftKeySupport hrightKeySupport).symm
    have hroot : left.1.secretKey.root = right.1.1.1.secretKey.root :=
      (programmedGlobal_secretKey_root_eq left.1 right.1 hrel.1
        hleftKeySupport hrightKeySupport).symm
    have hforgery : left.2.1.1 = right.2.1.1 :=
      congrArg Prod.fst hgood.1
    have htrace : left.2.2.2 = right.2.2.2 := hgood.2.2
    have hdecodeLeft : TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash left.2.2.1
          left.1.secretKey.parameter left.1.secretKey.root left.2.1.1.leafIndex
          (left.2.1.1.message, left.2.1.1.signature.randomness)) =
        some encoding := by
      simpa [sourceGlobalProgramResult, sourceGlobalExecutionResult,
        eraseGlobalChainKeygenView, actionTraceOutcome,
        Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey] using hdecode
    have hsourceUnrevealed :
        (chain, left.2.1.1.leafIndex, encoding chain) ∉
          GlobalReturnedChainValueCovered left.2.2.1 left.1.secretKey
            left.2.2.2.toSigningLog := by
      change (_, _) ∉ ReturnedChainValueCovered _ _ _ chain
      rw [returnedChainValueCovered_iff_mem_indices]
      exact hchainOrigin.1.forged_chain_coordinate_not_mem_returned encoding
        hdecodeLeft
    have hhash : Concrete.CacheView.encodingHash left.2.2.1
          left.1.secretKey.parameter left.1.secretKey.root left.2.1.1.leafIndex
          (left.2.1.1.message, left.2.1.1.signature.randomness) =
        Concrete.CacheView.encodingHash right.2.2.1.causal.cache
          left.1.secretKey.parameter left.1.secretKey.root left.2.1.1.leafIndex
          (left.2.1.1.message, left.2.1.1.signature.randomness) := by
      unfold Concrete.CacheView.encodingHash Concrete.CacheView.digestAt
      rw [hcausal.1 _ ⟨left.2.1.1.leafIndex, left.2.1.1.message,
        left.2.1.1.signature.randomness, rfl⟩]
    have hrightDecode : TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash right.2.2.1.causal.cache
          right.1.1.1.secretKey.parameter right.1.1.1.secretKey.root right.2.1.1.leafIndex
          (right.2.1.1.message, right.2.1.1.signature.randomness)) =
        some encoding := by
      rw [← hparameter, ← hroot, ← hforgery, ← hhash]
      exact hdecodeLeft
    have hencoding : actionTracedForgeryEncoding
        (globalHighMonitoredErasedResult right) = encoding := by
      unfold actionTracedForgeryEncoding
      rw [show Concrete.CacheView.encodingHash
          (globalHighMonitoredErasedResult right).1.2.2
          (globalHighMonitoredErasedResult right).1.1.1.2.parameter
          (globalHighMonitoredErasedResult right).1.1.1.2.root
          (globalHighMonitoredErasedResult right).1.2.1.forgery.leafIndex
          ((globalHighMonitoredErasedResult right).1.2.1.forgery.message,
            (globalHighMonitoredErasedResult
              right).1.2.1.forgery.signature.randomness) =
          Concrete.CacheView.encodingHash right.2.2.1.causal.cache
            right.1.1.1.secretKey.parameter right.1.1.1.secretKey.root right.2.1.1.leafIndex
            (right.2.1.1.message, right.2.1.1.signature.randomness) by
        rfl]
      rw [hrightDecode]
      rfl
    have hleftTable := trajectoryProgrammedGlobalChainKeygen_support_table
      left.1 hleftKeySupport
    have htables : left.1.table = right.1.1.2 :=
      hrel.1.1.toStable.1.1
    have hvalueLeft : left.2.1.1.signature.chainValue chain =
        globalKeygenChainValueTable left.1.cache left.1.secretKey
          (chain, left.2.1.1.leafIndex, encoding chain) := by
      simpa [sourceGlobalProgramResult, sourceGlobalExecutionResult,
        eraseGlobalChainKeygenView, actionTraceOutcome,
        globalKeygenChainValueTable, Concrete.materializePrecomputation,
        Concrete.precomputedSecretKey, keygenChainValueTable] using hvalue
    have hrightValue : right.1.1.2
        (chain, right.2.1.1.leafIndex, encoding chain) =
          right.2.1.1.signature.chainValue chain := by
      rw [hforgery, hleftTable, htables] at hvalueLeft
      exact hvalueLeft.symm
    have hrightUnrevealed :
        (chain, right.2.1.1.leafIndex, encoding chain) ∉
          GlobalReturnedChainValueCovered right.2.2.1.causal.cache
            right.1.1.1.secretKey right.2.2.2.toSigningLog := by
      intro hmem
      apply hsourceUnrevealed
      apply globalReturnedChainValueCovered_of_comparableCaches
        left.1.secretKey.parameter left.1.secretKey.root left.2.2.1 right.2.2.1.causal.cache
          left.1.secretKey right.1.1.1.secretKey left.2.2.2.toSigningLog
            right.2.2.2.toSigningLog
      · rfl
      · exact hparameter.symm
      · rfl
      · exact hroot.symm
      · exact congrArg AttackerActionTrace.toSigningLog htrace.symm
      · exact hcausal.1
      · simpa [hforgery] using hmem
    have hcovered :=
      globalHighMonitoredDetailedExecution_support_returnedCovered adversary
        right.1 right.2 hrightExecutionSupport
    let index : GlobalChainValueIndex :=
      (chain, right.2.1.1.leafIndex, encoding chain)
    let target := right.2.1.1.signature.chainValue chain
    have hprobe : RevealProbeOracleSimulation.ObservedAction.probe index target ∈
        right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
          (globalHighMonitoredErasedResult right) := by
      by_cases htop : (encoding chain).val = chainLength - 1
      · apply List.mem_append_right
        change RevealProbeOracleSimulation.ObservedAction.probe
            (chain, right.2.1.1.leafIndex, encoding chain)
            (right.2.1.1.signature.chainValue chain) ∈
          globalForgeryPrimaryProbeTrace
            (globalHighMonitoredErasedResult right)
        have hprimary := globalForgeryPrimaryProbeTrace_mem
          (globalHighMonitoredErasedResult right) chain
          (by rw [congrFun hencoding chain]; exact htop)
        rw [congrFun hencoding chain] at hprimary
        simpa [globalHighMonitoredErasedResult, actionTraceOutcome] using hprimary
      · -- Below the top digit the verifier hashed the forged value, so the cache holds it.
        apply List.mem_append_left
        have hverified : right.2.1.2 = true := by
          have hleftWon := hchainOrigin.1.1
          rw [GameOutcome.won_eq_true_iff] at hleftWon
          have hleftVerified : left.2.1.2 = true := by
            simpa [sourceGlobalProgramResult, sourceGlobalExecutionResult,
              eraseGlobalChainKeygenView, actionTraceOutcome] using hleftWon.2.2
          rw [← hgood.1]
          exact hleftVerified
        obtain ⟨initialCache, hverify⟩ :=
          globalHighMonitoredDetailedExecution_support_verify adversary right.1 right.2
            hrightExecutionSupport
        rw [hverified] at hverify
        have hpublicParameter : right.1.1.1.publicKey.parameter =
            right.1.1.1.secretKey.parameter :=
          keygen_parameter_eq right.1.1.1.keyResult
            (trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1.1
              hrightKeySupport)
        obtain ⟨output, hcached⟩ :=
          Concrete.CacheReplay.verify_true_chain_query_cached_as_in_largerCache
            right.1.1.1.publicKey right.2.1.1.leafIndex right.2.1.1.message
            right.2.1.1.signature encoding chain 0
            (by have hlt := (encoding chain).isLt; omega)
            initialCache right.2.2.1.causal.cache right.2.2.1.causal.cache hverify
            (by
              rw [hpublicParameter]
              erw [keygen_root_eq right.1.1.1.keyResult
                (trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1.1
                  hrightKeySupport)]
              exact hrightDecode) le_rfl
        rw [hpublicParameter] at hcached
        have hsome := Option.isSome_iff_exists.2 ⟨output, hcached⟩
        have hprobed := globalHighMonitoredDetailedExecution_support_chainProbed adversary
          right.1 right.2 hrightExecutionSupport
        rcases hprobed _ index target
            (by rw [globalChainInputProbe?_chainInput]; rfl) hsome with hmem | hrevealed
        · exact hmem
        · obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.1 hrevealed
          exact (hrightUnrevealed (hcovered.1 index value hvalue)).elim
    have hnoreveal : ∀ value,
        RevealProbeOracleSimulation.ObservedAction.reveal index value ∉
          right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
            (globalHighMonitoredErasedResult right) := by
      intro value hmem
      rcases List.mem_append.mp hmem with hprefix | hsuffix
      · exact hrightUnrevealed
          (hcovered.2 index value (by simpa [index] using hprefix))
      · obtain ⟨_, _, hprobe⟩ := globalForgeryPrimaryProbeTrace_all_probes _ _ hsuffix
        cases hprobe
    unfold RevealProbeOracleSimulation.ObservedHit
    dsimp only [globalHighMonitoredPublicProjection]
    apply globalRunObserved_eq_true_of_probe_mem_of_no_reveal
      right.1.1.2 AdaptiveRevealMonitor.State.empty
        (right.2.2.1.trace ++ globalForgeryPrimaryProbeTrace
          (globalHighMonitoredErasedResult right)) index target
    · simp [AdaptiveRevealMonitor.State.empty]
    · exact hprobe
    · simpa [index, target] using hrightValue
    · exact hnoreveal
  · unfold RevealProbeOracleSimulation.ObservedHit
    dsimp only [globalHighMonitoredPublicProjection]
    apply RevealProbeOracleSimulation.runObserved_append_eq_true_of_prefix
    exact right.2.2.1.bad_implies_runObserved right.1.1.2 hbad

end leanXmss.Security.CappedChain
end

end
