module

public import Proof.Game.Unlogged

section

@[expose] public section

/-!
# The encoding actions of a game run

An `EncodingActionTrace` is the list of actions the encoding monitor observes in a run: a fresh hash
query at an encoding input of some leaf index (`.query`), and a signing request whose encoding input
was fresh before it and cached after it (`.sign`, with that output). `encodingActionTraceUpdate`
appends one step's observation, and `appendVerificationEncodingObservation` the forgery's fresh
encoding query. `FreshSigningActionsRepresented`, `UnsignedEncodingEntriesRepresented` and
`PostSigningQueriesRepresented` state which cached encoding entries the trace records, and
`encodingActionTraceUpdate_signLeafIndices_sublist` keeps its signed leaf indices a sublist of the
signing trace's.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

abbrev EncodingActionTrace := List EncodingMonitor.ObservedAction

def SigningCacheTrace.leafIndices (trace : SigningCacheTrace) : List LeafIndex :=
  trace.map fun entry => entry.request.leafIndex

@[simp]
theorem SigningCacheTrace.leafIndices_append
    (left right : SigningCacheTrace) :
    (left ++ right).leafIndices = left.leafIndices ++ right.leafIndices := by
  simp [SigningCacheTrace.leafIndices]

def FreshSigningActionsRepresented
    (secretKey : SecretKey) (signingTrace : SigningCacheTrace)
    (actions : EncodingActionTrace) : Prop :=
  ∀ entry ∈ signingTrace, ∀ signature, entry.signature = some signature →
    entry.initialCache
        (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex
          (entry.request.message, signature.randomness)) = none →
    ∃ output before after,
      entry.finalCache
          (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex
            (entry.request.message, signature.randomness)) = some output ∧
      actions = before ++ [.sign entry.request.leafIndex output] ++ after

def UnsignedEncodingEntriesRepresented
    (parameter : PublicParameter) (root : Digest)
    (baseCache currentCache : QueryCache HashSpec)
    (signingTrace : SigningCacheTrace) (actions : EncodingActionTrace) : Prop :=
  ∀ leafIndex, leafIndex ∉ signingTrace.leafIndices → ∀ input output,
    encodingInputLeafIndex? parameter root input = some leafIndex →
    baseCache input = none → currentCache input = some output →
    ∃ before after,
      actions = before ++ [.query leafIndex output] ++ after

def PostSigningQueriesRepresented
    (secretKey : SecretKey) (signingTrace : SigningCacheTrace)
    (currentCache : QueryCache HashSpec) (actions : EncodingActionTrace) : Prop :=
  signingTrace.leafIndices.Nodup →
    ∀ entry ∈ signingTrace, ∀ signature signedOutput targetInput targetOutput,
      entry.signature = some signature →
      entry.initialCache
          (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex
            (entry.request.message, signature.randomness)) = none →
      entry.finalCache
          (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root entry.request.leafIndex
            (entry.request.message, signature.randomness)) = some signedOutput →
      encodingInputLeafIndex? secretKey.parameter secretKey.root targetInput = some entry.request.leafIndex →
      entry.finalCache targetInput = none → currentCache targetInput = some targetOutput →
      ∃ before middle after,
        actions = before ++ [.sign entry.request.leafIndex signedOutput] ++ middle ++
          [.query entry.request.leafIndex targetOutput] ++ after

theorem UnsignedEncodingEntriesRepresented.refl
    (parameter : PublicParameter) (root : Digest) (cache : QueryCache HashSpec) :
    UnsignedEncodingEntriesRepresented parameter root cache cache [] [] := by
  intro leafIndex _ input output _ hfresh hcached
  rw [hfresh] at hcached
  cases hcached

theorem FreshSigningActionsRepresented.append_actions
    {secretKey : SecretKey} {signingTrace : SigningCacheTrace}
    {actions : EncodingActionTrace}
    (hrepresented : FreshSigningActionsRepresented secretKey signingTrace actions)
    (suffix : EncodingActionTrace) :
    FreshSigningActionsRepresented secretKey signingTrace (actions ++ suffix) := by
  intro entry hentry signature hsignature hfresh
  obtain ⟨output, before, after, houtput, hactions⟩ :=
    hrepresented entry hentry signature hsignature hfresh
  refine ⟨output, before, after ++ suffix, houtput, ?_⟩
  rw [hactions]
  simp [List.append_assoc]

noncomputable def encodingObservation?
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace) :
    Option EncodingMonitor.ObservedAction := by
  classical
  cases input with
  | inl worldInput =>
      cases worldInput with
      | inl uniformInput => exact none
      | inr hashInput =>
          exact if initialState.1 hashInput = none then
            match encodingInputLeafIndex? secretKey.parameter secretKey.root hashInput with
            | none => none
            | some leafIndex => some (.query leafIndex output)
          else
            none
  | inr request =>
      exact match output with
      | none => none
      | some signature =>
          let input := Concrete.CacheView.encodingInput secretKey.parameter secretKey.root request.leafIndex
            (request.message, signature.randomness)
          if initialState.1 input = none then
            match finalState.1 input with
            | none => none
            | some hashOutput => some (.sign request.leafIndex hashOutput)
          else
            none

noncomputable def encodingActionTraceUpdate
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace)
    (trace : EncodingActionTrace) : EncodingActionTrace :=
  match encodingObservation? secretKey input initialState output finalState with
  | none => trace
  | some observation => trace ++ [observation]

theorem encodingActionTraceUpdate_eq_or_append
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace)
    (trace : EncodingActionTrace) :
    encodingActionTraceUpdate secretKey input initialState output finalState trace = trace ∨
      ∃ observation,
        encodingActionTraceUpdate secretKey input initialState output finalState trace =
          trace ++ [observation] := by
  unfold encodingActionTraceUpdate
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

theorem encodingActionTraceUpdate_signLeafIndices_sublist
    (secretKey : SecretKey)
    (input : (OracleWorld + SigningSpec).Domain)
    (initialState : QueryCache HashSpec × SigningCacheTrace)
    (output : (OracleWorld + SigningSpec).Range input)
    (finalState : QueryCache HashSpec × SigningCacheTrace)
    (trace : EncodingActionTrace)
    (hfinalTrace : finalState.2 = signingCacheTraceUpdate input initialState.1 output
      finalState.1 initialState.2)
    (hsublist : List.Sublist (EncodingMonitor.observedSignLeafIndices trace)
      initialState.2.leafIndices) :
    List.Sublist (EncodingMonitor.observedSignLeafIndices
        (encodingActionTraceUpdate secretKey input initialState output finalState trace))
      finalState.2.leafIndices := by
  classical
  cases input with
  | inl worldInput =>
      rw [hfinalTrace]
      cases worldInput with
      | inl uniformInput =>
          simpa [encodingActionTraceUpdate, encodingObservation?,
            signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hsublist
      | inr hashInput =>
          by_cases hfresh : initialState.1 hashInput = none
          · cases hleafIndex : encodingInputLeafIndex? secretKey.parameter secretKey.root hashInput with
            | none =>
                simpa [encodingActionTraceUpdate, encodingObservation?, hfresh, hleafIndex,
                  signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hsublist
            | some leafIndex =>
                simpa [encodingActionTraceUpdate, encodingObservation?, hfresh, hleafIndex,
                  signingCacheTraceUpdate, SigningCacheTrace.leafIndices,
                  EncodingMonitor.observedSignLeafIndices] using hsublist
          · simpa [encodingActionTraceUpdate, encodingObservation?, hfresh,
              signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hsublist
  | inr request =>
      rw [hfinalTrace]
      cases output with
      | none =>
          have hbase := hsublist.trans
            (List.sublist_append_left initialState.2.leafIndices [request.leafIndex])
          simpa [encodingActionTraceUpdate, encodingObservation?,
            signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hbase
      | some signature =>
          let signedInput := Concrete.CacheView.encodingInput secretKey.parameter secretKey.root
            request.leafIndex (request.message, signature.randomness)
          by_cases hfresh : initialState.1 signedInput = none
          · cases houtput : finalState.1 signedInput with
            | none =>
                have hbase := hsublist.trans
                  (List.sublist_append_left initialState.2.leafIndices [request.leafIndex])
                simpa [encodingActionTraceUpdate, encodingObservation?, signedInput,
                  hfresh, houtput, signingCacheTraceUpdate,
                  SigningCacheTrace.leafIndices] using hbase
            | some hashOutput =>
                have happend : List.Sublist
                    (EncodingMonitor.observedSignLeafIndices trace ++ [request.leafIndex])
                      (initialState.2.leafIndices ++ [request.leafIndex]) :=
                  hsublist.append (List.Sublist.refl [request.leafIndex])
                simpa [encodingActionTraceUpdate, encodingObservation?, signedInput,
                  hfresh, houtput, signingCacheTraceUpdate, SigningCacheTrace.leafIndices,
                  EncodingMonitor.observedSignLeafIndices] using happend
          · have hbase := hsublist.trans
                (List.sublist_append_left initialState.2.leafIndices [request.leafIndex])
            simpa [encodingActionTraceUpdate, encodingObservation?, signedInput,
              hfresh, signingCacheTraceUpdate, SigningCacheTrace.leafIndices] using hbase

def appendVerificationEncodingObservation
    (secretKey : SecretKey) (forgery : Forgery)
    (initialCache finalCache : QueryCache HashSpec)
    (trace : EncodingActionTrace) : EncodingActionTrace :=
  let input := Concrete.CacheView.encodingInput secretKey.parameter secretKey.root forgery.leafIndex
    (forgery.message, forgery.signature.randomness)
  if initialCache input = none then
    match finalCache input with
    | none => trace
    | some output => trace ++ [.query forgery.leafIndex output]
  else
    trace

end leanXMSS.Security
end

end
