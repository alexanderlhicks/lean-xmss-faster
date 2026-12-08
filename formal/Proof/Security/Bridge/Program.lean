module

public import Proof.Security.Bridge.Basic

section

@[expose] public section

/-!
# The programmed derivation cache

Answering every derivation of a seed up front is one uniform draw of a derivation table, recorded in
`progCache`. The cache holds only inputs naming the seed, and no tweakable input.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Bridge

open Seeded DeterministicSigning

noncomputable opaque otsSampleable : SampleableType (OtsPos → HashOutput) :=
  SampleableType.ofFintype (OtsPos → HashOutput)

noncomputable def sampleOts : ProbComp (OtsPos → HashOutput) :=
  @uniformSample _ otsSampleable

/-- The parameter a derivation table fixes. -/
def Derivations.parameter (d : Derivations) : PublicParameter := truncateHash d.param

def paramCache (seed : MasterSeed) (param : HashOutput) : QueryCache HashSpec :=
  (∅ : QueryCache HashSpec).cacheQuery (paramInput seed) param

noncomputable def otsCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (paramCache seed d.param) (otsInput d.parameter seed) d.ots

/-- Every derivation of `seed`, answered by `d`. -/
noncomputable def progCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (otsCache seed d) (rndInput d.parameter seed) d.rnd

/-! ## Entries -/

theorem paramCache_of_ne {seed : MasterSeed} {param : HashOutput} {x : HashInput}
    (hx : x ≠ paramInput seed) : paramCache seed param x = none := by
  rw [paramCache, QueryCache.cacheQuery_of_ne _ _ hx]
  rfl

theorem otsCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ paramInput seed) (hb : ∀ pos, x ≠ otsInput d.parameter seed pos) :
    otsCache seed d x = none := by
  rw [otsCache, cacheTable_apply_of_not_mem _ _ _ _ hb, paramCache_of_ne hp]

theorem progCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ paramInput seed) (hb : ∀ pos, x ≠ otsInput d.parameter seed pos)
    (hr : ∀ request, x ≠ rndInput d.parameter seed request) : progCache seed d x = none := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ hr, otsCache_of_not hp hb]

theorem rnd_ne_ots (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest)
    (pos' : OtsPos) : rndInput parameter seed request ≠ otsInput parameter seed pos' := by
  rw [otsInput_eq]
  exact rndInput_ne_keygen _ _ _ _ _ _ (Or.inl rfl)

theorem rnd_ne_param (parameter : PublicParameter) (seed seed' : MasterSeed) (request : SignRequest) :
    rndInput parameter seed request ≠ paramInput seed' := by
  rw [paramInput_eq]
  exact rndInput_ne_keygen _ _ _ _ _ _ (Or.inr rfl)

theorem progCache_param (seed : MasterSeed) (d : Derivations) :
    progCache seed d (paramInput seed) = some d.param := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos h => rnd_ne_param d.parameter seed seed pos h.symm,
    otsCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos h => otsInput_ne_param d.parameter seed seed pos h.symm,
    paramCache, QueryCache.cacheQuery_self]

theorem progCache_ots (seed : MasterSeed) (d : Derivations) (pos : OtsPos) :
    progCache seed d (otsInput d.parameter seed pos) = some (d.ots pos) := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun pos' h => rnd_ne_ots d.parameter seed pos' pos h.symm,
    otsCache, cacheTable_apply _ _ (otsInput_injective _ _)]

theorem progCache_rnd (seed : MasterSeed) (d : Derivations) (request : SignRequest) :
    progCache seed d (rndInput d.parameter seed request) = some (d.rnd request) := by
  rw [progCache, cacheTable_apply _ _ (rndInput_injective _ _)]

theorem progCache_tweakable {seed : MasterSeed} {d : Derivations} {x : HashInput} (hx : Tweakable x) :
    progCache seed d x = none :=
  progCache_of_not (fun h => paramInput_not_tweakable seed (h ▸ hx))
    (fun pos h => otsInput_not_tweakable _ seed pos (h ▸ hx))
    (fun request h => rndInput_not_tweakable _ seed request (h ▸ hx))

/-- Every programmed entry names the seed. -/
theorem seedHit_of_progCache {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hx : progCache seed d x ≠ none) : DerivationSeedHit x seed := by
  by_contra hhit
  apply hx
  exact progCache_of_not (fun h => hhit (h ▸ paramInput_seedHit seed))
    (fun pos h => hhit (h ▸ otsInput_seedHit _ seed pos))
    (fun request h => hhit (h ▸ rndInput_seedHit _ seed request))

theorem agreeOutside_overlay_progCache (seed : MasterSeed) (d : Derivations) (cache : QueryCache HashSpec) :
    AgreeOutside (fun input => SeedHit input seed) (overlay (progCache seed d) cache) cache := by
  intro x hx
  by_cases h : progCache seed d x = none
  · exact overlay_of_none h
  · exact absurd (seedHit_of_progCache h) hx

/-! ## Presampling -/

/-- Query every derivation of `seed`. -/
noncomputable def programDerivations (seed : MasterSeed) : OracleComp HashSpec Derivations := do
  let param ← Concrete.oracleHash (paramInput seed)
  let ots ← queryTable (otsInput (truncateHash param) seed)
  let rnd ← queryTable (rndInput (truncateHash param) seed)
  return ⟨param, ots, rnd⟩

/-- A uniform derivation table. -/
noncomputable def drawDerivations : ProbComp Derivations := do
  let param ← $ᵗ HashOutput
  let ots ← sampleOts
  let rnd ← sampleRandomizerOutputs
  pure ⟨param, ots, rnd⟩

theorem evalDist_run_bind_of {α β σ : Type} {c : OracleComp HashSpec α} {cache : QueryCache HashSpec}
    {sampler : ProbComp σ} {g : σ → α × QueryCache HashSpec}
    (h : ((simulateQ randomOracle c).run cache) =ᵈ (g <$> sampler))
    (k : α → OracleComp HashSpec β) :
    ((simulateQ randomOracle (c >>= k)).run cache) =ᵈ
      (sampler >>= fun s => (simulateQ randomOracle (k (g s).1)).run (g s).2) := by
  rw [simulateQ_bind, StateT.run_bind]
  exact (h.bind_left _).trans (.of_eq (bind_map_left _ _ _))

/-- Answering the derivations one by one is drawing the table at once. -/
theorem evalDist_programDerivations (seed : MasterSeed) :
    ((simulateQ randomOracle (programDerivations seed)).run ∅) =ᵈ
      (do
        let param ← $ᵗ HashOutput
        let ots ← sampleOts
        let rnd ← sampleRandomizerOutputs
        pure ((⟨param, ots, rnd⟩ : Derivations), progCache seed ⟨param, ots, rnd⟩)) := by
  unfold programDerivations
  have hparam : ((simulateQ randomOracle (Concrete.oracleHash (paramInput seed) :
      OracleComp HashSpec HashOutput)).run ∅) =ᵈ
        ((fun param => (param, paramCache seed param)) <$> ($ᵗ HashOutput)) := by
    change ((randomOracle (spec := HashSpec) (paramInput seed)).run ∅) =ᵈ _
    rw [QueryImpl.withCaching_run_none _ (QueryCache.empty_apply _)]
    rfl
  refine (evalDist_run_bind_of hparam _).trans ?_
  apply EvalDistEq.bind_right
  intro param
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_ots seed param) _).trans ?_
  apply EvalDistEq.bind_right
  intro ots
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_rnd seed param ots) _).trans ?_
  apply EvalDistEq.bind_right
  intro rnd
  rw [simulateQ_pure, StateT.run_pure]
  unfold progCache otsCache Derivations.parameter
  dsimp only
  exact EvalDistEq.rfl
where
  evalQ_fresh_ots (seed : MasterSeed) (param : HashOutput) :
      ((simulateQ randomOracle (queryTable (otsInput (truncateHash param) seed))).run
        (paramCache seed param)) =ᵈ
      ((fun ots => (ots, cacheTable (paramCache seed param)
        (otsInput (truncateHash param) seed) ots)) <$> sampleOts) :=
    letI := otsSampleable
    evalDist_queryTable_fresh _ (otsInput_injective _ _) _
      fun pos => paramCache_of_ne (otsInput_ne_param (truncateHash param) seed seed pos)
  evalQ_fresh_rnd (seed : MasterSeed) (param : HashOutput) (ots : OtsPos → HashOutput) :
      ((simulateQ randomOracle (queryTable (rndInput (truncateHash param) seed))).run
        (cacheTable (paramCache seed param) (otsInput (truncateHash param) seed) ots)) =ᵈ
      ((fun rnd => (rnd, cacheTable (cacheTable (paramCache seed param)
        (otsInput (truncateHash param) seed) ots) (rndInput (truncateHash param) seed) rnd)) <$>
          sampleRandomizerOutputs) :=
    letI := randomizerOutputsSampleableType
    evalDist_queryTable_fresh _ (rndInput_injective _ _) _ fun request => by
      rw [cacheTable_apply_of_not_mem _ _ _ _ fun pos' => rnd_ne_ots (truncateHash param) seed request pos',
        paramCache_of_ne (rnd_ne_param (truncateHash param) seed seed request)]

theorem evalDist_programDerivations_draw (seed : MasterSeed) {α : Type}
    (k : Derivations × QueryCache HashSpec → ProbComp α) :
    ((simulateQ randomOracle (programDerivations seed)).run ∅ >>= k) =ᵈ
      (drawDerivations >>= fun d => k (d, progCache seed d)) := by
  refine ((evalDist_programDerivations seed).bind_left k).trans (.of_eq ?_)
  unfold drawDerivations
  simp only [bind_assoc, pure_bind]

theorem mem_support_drawDerivations (d : Derivations) : d ∈ support drawDerivations := by
  obtain ⟨param, ots, rnd⟩ := d
  have hu : ∀ {α : Type} (inst : SampleableType α) [Fintype α] (x : α), x ∈ support (@uniformSample α inst) :=
    fun inst _ x => @mem_support_uniformSample _ inst x
  unfold drawDerivations
  rw [mem_support_bind_iff]
  refine ⟨param, hu _ param, ?_⟩
  rw [mem_support_bind_iff]
  refine ⟨ots, hu otsSampleable ots, ?_⟩
  rw [mem_support_bind_iff]
  exact ⟨rnd, hu randomizerOutputsSampleableType rnd, by simp⟩

end leanXmss.Security.Bridge
end

end
