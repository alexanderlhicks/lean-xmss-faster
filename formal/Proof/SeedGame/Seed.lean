module

public import Proof.SeedGame.Shape

section

@[expose] public section

/-!
# Eliminating the seeds

The real game hashes the key's seed `S_0` into a uniform scheme seed `S`, leaving one cache entry
that names `S_0`. Presampling every derivation of `S` and the model's key generation, which never
query `"leanXMSS" || S_0`, the rest of the real game erases to the table game over the clean cache
with the entry of `S_0` and the programmed derivations laid on top (`evalDist_realAfterSeed`): the
model's key generation never queries a derivation, so it runs over the programmed cache as over the
empty one. Every laid entry names `S_0` or `S`, two seeds independent of the clean game, so
dropping them all costs at most one `2^-256` guess per expected seed-shaped query of the clean game
(`forgeAdvantage_le_clean`), each query stopped at the first that names either seed.
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

theorem run_progCache (seed : MasterSeed) (d : Derivations) :
    (simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d) =
      (fun p => (p.1, overlay (progCache seed d) p.2)) <$>
        (simulateQ randomOracle (honestRun d).withQueryLog).run ∅ := by
  conv_lhs => rw [← overlay_empty (progCache seed d)]
  exact OnlyQueries.run_overlay (honestRun_tweakable d).withQueryLog (E := progCache seed d)
    (fun x hx => progCache_tweakable hx) ∅

/-- The table game with the programmed derivations dropped from the cache. -/
noncomputable def cleanGame (adversary : leanXmss.Generic.Security.Adversary) : ProbComp Bool := do
  let d ← drawDerivations
  let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
  (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
    (modelPublicKey d p.1) (modelSecretKey d p.1))).run' p.2

theorem mem_support_progCache {seed : MasterSeed} {d : Derivations}
    {p : (Digest × QueryLog HashSpec) × QueryCache HashSpec}
    (hp : p ∈ support ((simulateQ randomOracle (honestRun d).withQueryLog).run ∅)) :
    (p.1, overlay (progCache seed d) p.2) ∈
      support ((simulateQ randomOracle (honestRun d).withQueryLog).run (progCache seed d)) := by
  rw [run_progCache, support_map]
  exact ⟨p, hp, rfl⟩

/-- The real game after the seed hash, from the cache naming `S_0`: the table game over the clean
cache with the entry of `S_0` and the programmed derivations of `S` laid on top. -/
theorem evalDist_realAfterSeed (adversary : leanXmss.Generic.Security.Adversary)
    (seed keySeed : MasterSeed) :
    ((simulateQ romImpl (realAfterSeed adversary seed)).run' (keySeedCache keySeed seed)) =ᵈ
      (do
        let d ← drawDerivations
        let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
        (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
          (modelPublicKey d p.1) (modelSecretKey d p.1))).run'
            (overlay (keySeedCache keySeed seed) (overlay (progCache seed d) p.2))) := by
  have hkey : ∀ x, keySeedCache keySeed seed x ≠ none → x = leanXmss.Generic.seedHashInput keySeed := by
    intro x hx
    by_contra hne
    exact hx (by rw [keySeedCache, QueryCache.cacheQuery_of_ne _ _ hne]; rfl)
  have hrun : (simulateQ randomOracle (preparation seed)).run (keySeedCache keySeed seed) =
      (fun p => (p.1, overlay (keySeedCache keySeed seed) p.2)) <$>
        (simulateQ randomOracle (preparation seed)).run ∅ := by
    conv_lhs => rw [← overlay_empty (keySeedCache keySeed seed)]
    refine (preparation_long seed).run_overlay (fun x hx => ?_) ∅
    by_contra hne
    exact not_long_seedHashInput keySeed (hkey x hne ▸ hx)
  refine (evalDist_presample_computation _ (liftM (preparation seed) : OracleComp OracleWorld _)
    (keySeedCache keySeed seed)).trans ?_
  rw [lift_hash_romImpl, hrun, bind_map_left]
  refine ((run_preparation seed).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind]
  apply EvalDistEq.bind_right
  intro d
  rw [run_progCache, bind_map_left]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro p hp
  have h := prepared_of_mem seed d p.1 _ (mem_support_progCache hp)
  rw [StateT.run'_eq, StateT.run'_eq]
  have hdisj : ∀ x, keySeedCache keySeed seed x ≠ none → overlay (progCache seed d) p.2 x = none := by
    intro x hx0
    have hxk := hkey x hx0
    have hprog : progCache seed d x = none := by
      by_contra hne
      exact not_derivationSeedHit_of_keySeedHit hxk (seedHit_of_progCache hne)
    rw [overlay_of_none hprog]
    exact (honestRun_tweakable d).withQueryLog.run_cache_of_not ∅ x
      (fun ht => not_seedShape_of_tweakable ht (.inl ⟨keySeed, hxk⟩)) p hp
  exact ((erases_afterKeygen adversary h).evalDist_run _ (le_overlay_of_disjoint hdisj)).map _

theorem agreeOutside_seeds (d : Derivations) (cache : QueryCache HashSpec)
    (seeds : MasterSeed × MasterSeed) :
    AgreeOutside (fun input => SeedsHit input seeds)
      (overlay (keySeedCache seeds.2 seeds.1) (overlay (progCache seeds.1 d) cache)) cache := by
  intro x hx
  have hkey : keySeedCache seeds.2 seeds.1 x = none := by
    rw [keySeedCache, QueryCache.cacheQuery_of_ne _ _ fun h => hx (.inl h)]
    rfl
  rw [overlay_of_none hkey]
  exact agreeOutside_overlay_progCache seeds.1 d cache x fun h => hx (.inr h)

theorem prEvent_bind_le_add_tsum {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (p : β → Prop) (e : α → ℝ≥0∞)
    (h : ∀ a ∈ support mx, Pr{let x ← f a}[p x] ≤ Pr{let x ← g a}[p x] + e a) :
    Pr{let x ← mx >>= f}[p x] ≤ Pr{let x ← mx >>= g}[p x] + ∑' a, Pr{let x ← mx}[x = a] * e a := by
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · exact (mul_le_mul' le_rfl (h a ha)).trans_eq (mul_add ..)
  · simp [(prEvent_eq_zero_of_not_mem_support _) ha]

/-- The clean game's expected seed-shaped queries after key generation, the table signer's and the
verification's included. -/
noncomputable def cleanSeedQueries (adversary : leanXmss.Generic.Security.Adversary) : ℝ≥0∞ :=
  ∑' d, Pr{let x ← drawDerivations}[x = d] *
    ∑' p, Pr{let x ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅}[x = p] *
      expectedSimulatedQueryCount romImpl (hashBad SeedShape)
        (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d p.1)
          (modelSecretKey d p.1)) p.2

/-- **Eliminating both seeds**: at most the clean game, and one `2^-256` guess per expected
seed-shaped query of the clean game. -/
theorem forgeAdvantage_le_clean (adversary : leanXmss.Generic.Security.Adversary) :
    leanXmss.Generic.Security.forgeAdvantage adversary ≤
      Pr{let x ← cleanGame adversary}[x = true] +
        1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * cleanSeedQueries adversary := by
  have hadv : leanXmss.Generic.Security.forgeAdvantage adversary =
      Pr{let x ← (simulateQ romImpl (leanXmss.Generic.Security.gameCore adversary :
        OracleComp OracleWorld Bool)).run' ∅}[x = true] := by
    unfold leanXmss.Generic.Security.forgeAdvantage leanXmss.Generic.Security.experiment
    rw [← probOutput_countHashQueries, simulateQ_countHashQueries]
    rfl
  have hreal : ((simulateQ romImpl (leanXmss.Generic.Security.gameCore adversary :
      OracleComp OracleWorld Bool)).run' ∅) =ᵈ
      (sampleSeeds >>= fun seeds =>
        (simulateQ romImpl (realAfterSeed adversary seeds.1)).run' (keySeedCache seeds.2 seeds.1)) := by
    rw [gameCore_eq_seedHash, run'_lift_sample_bind]
    simp only [run'_query_bind, run_seedHash, bind_map_left, sampleSeeds, bind_assoc, pure_bind]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact evalDist_sampleMasterSeed.symm.bind_left _
  have hswap : (sampleSeeds >>= fun seeds =>
      (simulateQ romImpl (realAfterSeed adversary seeds.1)).run' (keySeedCache seeds.2 seeds.1)) =ᵈ
      (do
        let d ← drawDerivations
        let p ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅
        let seeds ← sampleSeeds
        (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
          (modelPublicKey d p.1) (modelSecretKey d p.1))).run'
            (overlay (keySeedCache seeds.2 seeds.1) (overlay (progCache seeds.1 d) p.2))) := by
    have hseeds : (sampleSeeds >>= fun seeds =>
        (simulateQ romImpl (realAfterSeed adversary seeds.1)).run' (keySeedCache seeds.2 seeds.1)) =ᵈ
        (sampleSeeds >>= fun seeds => drawDerivations >>= fun d =>
          (simulateQ randomOracle (honestRun d).withQueryLog).run ∅ >>= fun p =>
            (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary)
              (modelPublicKey d p.1) (modelSecretKey d p.1))).run'
                (overlay (keySeedCache seeds.2 seeds.1) (overlay (progCache seeds.1 d) p.2))) :=
      EvalDistEq.bind_right _ fun seeds => evalDist_realAfterSeed adversary seeds.1 seeds.2
    refine hseeds.trans ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_)
    exact EvalDistEq.bind_right _ fun d => OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [hadv, (hreal.trans hswap).prEvent_eq (· = true)]
  calc _ ≤ Pr{let x ← cleanGame adversary}[x = true] +
        ∑' d, Pr{let x ← drawDerivations}[x = d] *
          ∑' p, Pr{let x ← (simulateQ randomOracle (honestRun d).withQueryLog).run ∅}[x = p] *
            (1 / ((2 ^ 256 : Nat) : ℝ≥0∞) * expectedSimulatedQueryCount romImpl (hashBad SeedShape)
              (Seeded.gameRest (tableScheme d.rnd) (toModelAdversary adversary) (modelPublicKey d p.1)
                (modelSecretKey d p.1)) p.2) :=
      prEvent_bind_le_add_tsum _ _ _ _ _ fun d _ =>
        prEvent_bind_le_add_tsum _ _ _ _ _ fun p _ =>
          probEvent_sampled_cache_change_le shapedGuessBound_seeds _ _ p.2 (agreeOutside_seeds d p.2) _
    _ = _ := by
      rw [cleanSeedQueries, ← ENNReal.tsum_mul_left]
      refine congrArg _ (tsum_congr fun d => ?_)
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun p => by ring

end leanXmss.Security.Bridge
end

end
