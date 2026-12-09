module

public import Proof.SeedGame.Signer

section

@[expose] public section

/-!
# The real game as the model's

The statement's adversary is a model adversary whose signing requests and answers are translated.
Under the prepared cache, the real game after key generation erases to the model's game with the
table signer: the transcripts correspond entry by entry, and the forgery wins in one exactly when its
translation wins in the other.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-! ## Logged simulations with translated logs -/

theorem Erases.simulateQ_writer_map {ι κ : Type} {source : OracleSpec ι} {target : OracleSpec κ}
    {α L L' : Type} (known : QueryCache target)
    (left : QueryImpl source (WriterT (List L) (OracleComp target)))
    (right : QueryImpl source (WriterT (List L') (OracleComp target))) (g : L' → L)
    (h : ∀ input, Erases known (left input).run
      ((fun p => (p.1, p.2.map g)) <$> (right input).run))
    (computation : OracleComp source α) :
    Erases known (simulateQ left computation).run
      ((fun p => (p.1, p.2.map g)) <$> (simulateQ right computation).run) := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      simp only [simulateQ_pure, WriterT.run_pure', map_pure]
      exact .pure _
  | query_bind input next ih =>
      simp only [simulateQ_query_bind, WriterT.run_bind', map_bind]
      show Erases known ((left input).run >>= fun x =>
          Prod.map id (x.2 ++ ·) <$> (simulateQ left (next x.1)).run)
        ((right input).run >>= fun a => (fun p => (p.1, p.2.map g)) <$>
          (Prod.map id (a.2 ++ ·) <$> (simulateQ right (next a.1)).run))
      have hright : ((right input).run >>= fun a => (fun p => (p.1, p.2.map g)) <$>
            (Prod.map id (a.2 ++ ·) <$> (simulateQ right (next a.1)).run)) =
          ((fun p => (p.1, p.2.map g)) <$> (right input).run) >>= fun a =>
            Prod.map id (a.2 ++ ·) <$> ((fun p => (p.1, p.2.map g)) <$>
              (simulateQ right (next a.1)).run) := by
        rw [bind_map_left]
        apply bind_congr
        intro a
        simp only [Functor.map_map]
        congr 1
        funext q
        simp [List.map_append]
      rw [hright]
      exact (h input).bind _ _ fun a => (ih a.1).map _

theorem Erases.of_eq {ι : Type} {spec : OracleSpec ι} {α : Type} {known : QueryCache spec}
    {left right : OracleComp spec α} (h : left = right) : Erases known left right :=
  h ▸ .refl known left

theorem liftM_hash_map {α β : Type} (f : α → β) (c : OracleComp HashSpec α) :
    (liftM (f <$> c) : OracleComp OracleWorld β) = f <$> (liftM c : OracleComp OracleWorld α) := by
  rw [map_eq_bind_pure_comp, liftM_bind, map_eq_bind_pure_comp]
  simp only [Function.comp_def, liftM_pure]

/-! ## The adversary -/

def toModelReq (request : leanXmss.Generic.SigningRequest) : SignRequest := ⟨request.leafIndex, request.message⟩

def toRealReq (request : SignRequest) : leanXmss.Generic.SigningRequest := ⟨request.leafIndex,
    request.message⟩

/-- A real forgery as the model's: its signature's leaf index moves to the claim. -/
def toModelForgery (forgery : leanXmss.Generic.Forgery) : Forgery :=
  ⟨forgery.signature.leafIndex, forgery.message, toModelSig forgery.signature⟩

/-- Answer the statement adversary's queries with the model's oracles: its two hashes tagged, each
signature translated. -/
noncomputable def adversaryImpl :
    QueryImpl (leanXmss.Generic.OracleWorld + leanXmss.Generic.SigningOracleSpec)
      (OracleComp (OracleWorld + SigningSpec))
  | .inl (.inl n) => liftM ((OracleWorld + SigningSpec).query (.inl (.inl n)))
  | .inl (.inr (.inl x)) => keccakAnswer <$>
      liftM ((OracleWorld + SigningSpec).query (.inl (.inr (keccakTag ++ x))))
  | .inl (.inr (.inr y)) => xofAnswer <$>
      liftM ((OracleWorld + SigningSpec).query (.inl (.inr (xofTag ++ y))))
  | .inr request => Option.map (toRealSig request.leafIndex) <$>
      liftM ((OracleWorld + SigningSpec).query (.inr (toModelReq request)))

/-- The statement's adversary as a model adversary. -/
noncomputable def toModelAdversary (adversary : leanXmss.Generic.Security.Adversary) : Adversary where
  main publicKey := toModelForgery <$> simulateQ adversaryImpl (adversary.main (toRealPk publicKey))

/-- A model transcript entry as the real one. -/
def toRealEntry (entry : (_ : SignRequest) × Option Signature) :
    (_ : leanXmss.Generic.SigningRequest) × Option leanXmss.Generic.Signature :=
  ⟨toRealReq entry.1, entry.2.map (toRealSig entry.1.leafIndex)⟩

theorem valid_map (log : QueryLog SigningSpec) :
    leanXmss.Generic.SigningTranscript.NoLeafIndexReused (log.map toRealEntry) ↔ SigningTranscript.Valid
        log := by
  simp only [leanXmss.Generic.SigningTranscript.NoLeafIndexReused, SigningTranscript.Valid, List.map_map]
  rfl

theorem contains_map (log : QueryLog SigningSpec) (forgery : leanXmss.Generic.Forgery) :
    leanXmss.Generic.SigningTranscript.Contains (log.map toRealEntry) forgery ↔
      SigningTranscript.Contains log (toModelForgery forgery) := by
  rcases forgery with ⟨fmessage, fsignature⟩
  simp only [leanXmss.Generic.SigningTranscript.Contains, leanXmss.Transfer.SufCma.SignerReturnedForgery, SigningTranscript.Contains,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨entry, hentry, rfl⟩, hmessage, hsignature⟩
    obtain ⟨request, answer⟩ := entry
    cases answer with
    | none => simp [toRealEntry] at hsignature
    | some signature =>
        simp only [toRealEntry, Option.map_some, Option.some.injEq] at hsignature
        refine ⟨⟨request, some signature⟩, hentry, ?_, ?_⟩
        · subst hsignature
          simp only [toModelForgery, Forgery.request, toRealSig_leafIndex]
          rw [← hmessage]
          rfl
        · subst hsignature
          simp [toModelForgery]
  · rintro ⟨entry, hentry, hrequest, hsignature⟩
    refine ⟨toRealEntry entry, ⟨entry, hentry, rfl⟩, ?_, ?_⟩
    · simp only [toRealEntry, toRealReq]
      rw [hrequest]
      rfl
    · simp only [toRealEntry, hsignature, Option.map_some]
      rw [hrequest]
      simp [Forgery.request, toModelForgery]

/-! ## The real game -/

theorem liftM_simulateQ {ι : Type} {spec : OracleSpec ι} {α : Type}
    (impl : QueryImpl spec (OracleComp HashSpec)) (X : OracleComp spec α) :
    (liftM (simulateQ impl X) : OracleComp OracleWorld α) =
      simulateQ (fun t => (liftM (impl t) : OracleComp OracleWorld _)) X := by
  induction X using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih => simp [ih]

theorem tagImpl_liftM_prob {α : Type} (p : ProbComp α) :
    simulateQ tagImpl (liftM p : OracleComp leanXmss.Generic.OracleWorld α) =
      (liftM p : OracleComp OracleWorld α) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n k ih =>
      simp only [liftM_bind, simulateQ_bind, ih]
      congr 1

theorem tagImpl_hashW (t : leanXmss.Generic.SchemeHashSpec.Domain) :
    simulateQ tagImpl (leanXmss.Transfer.hashW leanXmss.HashSig.xofPrefix t) =
      (liftM (tagHash t) : OracleComp OracleWorld _) := by
  rcases t with m | ⟨m, k⟩
  · simp [leanXmss.Transfer.hashW, tagImpl, tagHash, Concrete.oracleHash]
    rfl
  · simp [leanXmss.Transfer.hashW, tagImpl, tagHash, Concrete.oracleHash]
    rfl

/-- A writer simulation, then a simulation of what it runs, is the writer simulation of the
composed steps. -/
theorem simulateQ_writer_run {ι ι₁ ι₂ : Type} {spec : OracleSpec ι} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {L : Type} [EmptyCollection L] [Append L] [LawfulAppend L]
    (D : QueryImpl spec₁ (OracleComp spec₂)) (so : QueryImpl spec (WriterT L (OracleComp spec₁)))
    (so' : QueryImpl spec (WriterT L (OracleComp spec₂)))
    (h : ∀ t, simulateQ D (so t).run = (so' t).run) {α : Type} (oa : OracleComp spec α) :
    simulateQ D (simulateQ so oa).run = (simulateQ so' oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, WriterT.run_bind', h, ih, simulateQ_map]

/-- The real key generation and signer, their hashes in the model's oracle. -/
noncomputable def realSign (secretKey : leanXmss.Generic.SecretKey) (request : leanXmss.Generic.SigningRequest) :
    OracleComp HashSpec (Option leanXmss.Generic.Signature) :=
  simulateQ tagHash (leanXmss.Generic.KeyGenerationAndSigning.signWithHash
    (m := OracleComp leanXmss.Generic.SchemeHashSpec) secretKey request.leafIndex request.message)

/-- The real signer, lifted to the model's world. -/
noncomputable def realSigning (secretKey : leanXmss.Generic.SecretKey) :
    QueryImpl leanXmss.Generic.SigningOracleSpec (OracleComp OracleWorld) :=
  fun request => liftM (realSign secretKey request)

/-- The statement adversary's oracles in the model's world: its hashes tagged, its requests answered
by the real signer and logged. -/
noncomputable def realOracles (secretKey : leanXmss.Generic.SecretKey) :
    QueryImpl (leanXmss.Generic.OracleWorld + leanXmss.Generic.SigningOracleSpec)
      (WriterT (QueryLog leanXmss.Generic.SigningOracleSpec) (OracleComp OracleWorld)) :=
  (fun input => (liftM (tagImpl input) :
    WriterT (QueryLog leanXmss.Generic.SigningOracleSpec) (OracleComp OracleWorld) _)) +
  (realSigning secretKey).withLogging

/-- The real game after key generation. -/
noncomputable def realRest (adversary : leanXmss.Generic.Security.Adversary)
    (publicKey : leanXmss.HashSig.PublicKey) (secretKey : leanXmss.Generic.SecretKey) :
    OracleComp OracleWorld Bool := do
  let ((forgery, log) : leanXmss.Generic.Forgery × QueryLog leanXmss.Generic.SigningOracleSpec) ←
    (simulateQ (realOracles secretKey) (adversary.main publicKey)).run
  let verified ← liftM (simulateQ tagHash (leanXmss.Generic.Verification.verifyWithHash
    (m := OracleComp leanXmss.Generic.SchemeHashSpec) publicKey forgery.message forgery.signature))
  return decide (leanXmss.Generic.SigningTranscript.NoLeafIndexReused log ∧
    ¬leanXmss.Generic.SigningTranscript.Contains log forgery) && verified

theorem tagImpl_hashW_simulateQ {α : Type} (X : OracleComp leanXmss.Generic.SchemeHashSpec α) :
    simulateQ tagImpl (simulateQ (leanXmss.Transfer.hashW leanXmss.HashSig.xofPrefix) X) =
      (liftM (simulateQ tagHash X) : OracleComp OracleWorld α) := by
  rw [← QueryImpl.simulateQ_compose, liftM_simulateQ]
  exact congrArg (simulateQ · X) (funext fun t => by rw [QueryImpl.apply_compose, tagImpl_hashW])

/-- **The statement's game in the model's oracle**: sample `S`, generate the keys, then the rest. -/
theorem taggedGame_eq (adversary : leanXmss.Generic.Security.Adversary) :
    taggedGame adversary = (liftM leanXmss.HashSig.sampleMasterSeed : OracleComp OracleWorld _) >>=
      fun seed => (liftM (realKeygen seed) : OracleComp OracleWorld _) >>= fun keys =>
        realRest adversary keys.1 keys.2 := by
  unfold taggedGame leanXmss.Transfer.romGame
  rw [simulateQ_bind, tagImpl_liftM_prob]
  refine bind_congr fun seed => ?_
  rw [simulateQ_bind, tagImpl_hashW_simulateQ]
  refine bind_congr fun keys => ?_
  obtain ⟨publicKey, secretKey⟩ := keys
  unfold realRest
  rw [simulateQ_bind, simulateQ_writer_run tagImpl _ (realOracles secretKey)]
  · refine bind_congr fun result => ?_
    obtain ⟨forgery, log⟩ := result
    simp only [simulateQ_bind, simulateQ_pure, tagImpl_hashW_simulateQ]
    rfl
  · rintro (input | request)
    · simp only [QueryImpl.add_apply_inl, realOracles]
      change simulateQ tagImpl ((fun a => (a, (∅ : QueryLog leanXmss.Generic.SigningOracleSpec))) <$>
        (liftM (leanXmss.Generic.OracleWorld.query input) : OracleComp _ _)) =
          (fun a => (a, (∅ : QueryLog leanXmss.Generic.SigningOracleSpec))) <$> tagImpl input
      rw [simulateQ_map, simulateQ_spec_query]
    · simp only [QueryImpl.add_apply_inr, realOracles, realSigning, realSign,
        leanXmss.Transfer.signingOracle, QueryImpl.run_withLogging_apply, simulateQ_bind,
        simulateQ_pure, tagImpl_hashW_simulateQ]
      rfl

namespace Prepared

variable {seed : MasterSeed} {d : Derivations}
  {result : Digest × QueryLog HashSpec}
  {cache : QueryCache HashSpec}

theorem erases_oracles (h : Prepared seed d result cache)
    (input : (leanXmss.Generic.OracleWorld + leanXmss.Generic.SigningOracleSpec).Domain) :
    Erases (worldKnown cache)
      ((realOracles ⟨seed, d.parameter, d.prf, result.1⟩) input).run
      ((fun p => (p.1, p.2.map toRealEntry)) <$>
        (((forwardOracles + signingOracle (tableScheme d.rnd) (modelSecretKey d result)) ∘ₛ
          adversaryImpl) input).run) := by
  cases input with
  | inl input =>
      apply Erases.of_eq
      rcases input with n | x | y
      · simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, adversaryImpl, realOracles]
        rfl
      · simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, adversaryImpl, realOracles,
          simulateQ_map, WriterT.run_map', Functor.map_map]
        rfl
      · simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, adversaryImpl, realOracles,
          simulateQ_map, WriterT.run_map', Functor.map_map]
        rfl
  | inr request =>
      simp only [QueryImpl.add_apply_inr, QueryImpl.apply_compose, adversaryImpl, simulateQ_map,
        simulateQ_spec_query, WriterT.run_map', realOracles, realSigning, realSign, signingOracle,
        QueryImpl.run_withLogging_apply, tableScheme]
      have key := (h.erases_sign request.leafIndex request.message).lift_hash.bind
        (fun u => (pure (u, [(⟨request, u⟩ :
          (r : leanXmss.Generic.SigningRequest) × Option leanXmss.Generic.Signature)]) :
          OracleComp OracleWorld _))
        (fun u => (pure (u, [(⟨request, u⟩ :
          (r : leanXmss.Generic.SigningRequest) × Option leanXmss.Generic.Signature)]) :
          OracleComp OracleWorld _)) fun u => .pure _
      convert key using 1
      · rfl
      simp only [liftM_hash_map, map_bind, bind_map_left, map_pure, Prod.map_apply, id_eq,
        List.map_cons, List.map_nil]
      rfl

theorem erases_rest (h : Prepared seed d result cache)
    (adversary : leanXmss.Generic.Security.Adversary) :
    Erases (worldKnown cache)
      (realRest adversary ⟨result.1, d.parameter⟩ ⟨seed, d.parameter, d.prf, result.1⟩)
      (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d result)
        (modelSecretKey d result)) := by
  unfold realRest Seeded.gameRest toModelAdversary
  simp only [simulateQ_map, WriterT.run_map', ← QueryImpl.simulateQ_compose]
  have hsim := Erases.simulateQ_writer_map (worldKnown cache) _ _ toRealEntry h.erases_oracles
    (adversary.main (toRealPk (modelPublicKey d result)))
  refine Erases.trans (hsim.bind _ _ fun _ => Erases.refl _ _) (Erases.of_eq ?_)
  rw [bind_map_left, bind_map_left]
  apply bind_congr
  intro p
  simp only [tableScheme, Concrete.scheme, valid_map, contains_map]
  rw [tag_verify_real]
  rfl

end Prepared

end leanXmss.Security.Bridge
end

end
