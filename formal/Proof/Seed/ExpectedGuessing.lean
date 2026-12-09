module

public import Proof.Seed.CacheCoupling

section

@[expose] public section

/-!
# Guessing a sampled seed, in expectation

A seed sampled independently of a computation is named by an input of the right shape with
probability at most `ε`, and by no other input (`ShapedGuessBound`). The computation then names it
with probability at most `ε` times its expected number of queries of that shape
(`probOutput_stopBefore_le_expected`), and running it from seed-dependent caches that agree with a
fixed cache outside the seed's inputs changes an event's probability by at most that much
(`probEvent_sampled_cache_change_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Security.Seeded

/-- An input names a sampled seed with probability at most `ε`, and only an input of shape `shape`
names one. -/
structure ShapedGuessBound {σ : Type} (sampler : ProbComp σ) (hit : HashInput → σ → Prop)
    (shape : HashInput → Prop) (ε : ℝ≥0∞) : Prop where
  guess : ∀ input, Pr{let s ← sampler}[hit input s] ≤ ε
  shaped : ∀ input s, hit input s → shape input

open scoped Classical in
theorem ShapedGuessBound.hashBad_le {σ : Type} {sampler : ProbComp σ} {hit : HashInput → σ → Prop}
    {shape : HashInput → Prop} {ε : ℝ≥0∞} (hhit : ShapedGuessBound sampler hit shape ε)
    (input : OracleWorld.Domain) :
    Pr{let s ← sampler}[hashBad (fun x => hit x s) input] ≤
      ε * (if hashBad shape input then 1 else 0) := by
  cases input with
  | inl _ => simp [hashBad]
  | inr x =>
      by_cases hx : shape x
      · rw [ite_eq_left (show hashBad shape (.inr x) from hx), mul_one]
        exact hhit.guess x
      · rw [ite_eq_right (show ¬hashBad shape (.inr x) from hx), mul_zero]
        exact le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun s h => hx (hhit.shaped x s h))

open scoped Classical in
/-- **A sampled seed is named with probability at most `ε` per expected query of its shape.** -/
theorem probOutput_stopBefore_le_expected {σ : Type} {sampler : ProbComp σ}
    {hit : HashInput → σ → Prop} {shape : HashInput → Prop} {ε : ℝ≥0∞}
    (hhit : ShapedGuessBound sampler hit shape ε) {α : Type} (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) :
    Pr{let x ← sampler >>= fun s =>
      (simulateQ romImpl (stopBefore (hashBad fun input => hit input s) computation)).run' cache}[x = none] ≤
        ε * expectedSimulatedQueryCount romImpl (hashBad shape) computation cache := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => simp [stopBefore_pure]
  | query_bind input next ih =>
      set run := (romImpl input).run cache
      have hstep : ∀ s, Pr{let x ← (simulateQ romImpl (stopBefore (hashBad fun x => hit x s)
          (liftM (OracleWorld.query input) >>= next))).run' cache}[x = none] ≤
          (if hashBad (fun x => hit x s) input then 1 else 0) +
            ∑' r, Pr{let x ← run}[x = r] * Pr{let x ← (simulateQ romImpl
              (stopBefore (hashBad fun x => hit x s) (next r.1))).run' r.2}[x = none] := by
        intro s
        rw [stopBefore_query_bind]
        split
        · simp
        · rw [run'_query_bind, OracleComp.prEvent_bind_eq_tsum, zero_add]
      rw [expectedSimulatedQueryCount_query_bind_tsum, OracleComp.prEvent_bind_eq_tsum]
      calc _ ≤ ∑' s, Pr{let x ← sampler}[x = s] * ((if hashBad (fun x => hit x s) input then 1 else 0) +
              ∑' r, Pr{let x ← run}[x = r] * Pr{let x ← (simulateQ romImpl
                (stopBefore (hashBad fun x => hit x s) (next r.1))).run' r.2}[x = none]) :=
            tsum_le_tsum fun s => mul_le_mul' le_rfl (hstep s)
        _ = Pr{let s ← sampler}[hashBad (fun x => hit x s) input] +
              ∑' r, Pr{let x ← run}[x = r] * Pr{let x ← sampler >>= fun s => (simulateQ romImpl
                (stopBefore (hashBad fun x => hit x s) (next r.1))).run' r.2}[x = none] := by
            simp only [mul_add, tsum_add, OracleComp.prEvent_bind_eq_tsum]
            congr 1
            · rw [OracleComp.prEvent_eq_tsum_ite]
              exact tsum_congr fun s => by split <;> simp
            · simp only [← ENNReal.tsum_mul_left]
              rw [tsum_comm]
              exact tsum_congr fun r => tsum_congr fun s => mul_left_comm _ _ _
        _ ≤ ε * (if hashBad shape input then 1 else 0) +
              ∑' r, Pr{let x ← run}[x = r] *
                (ε * expectedSimulatedQueryCount romImpl (hashBad shape) (next r.1) r.2) :=
            add_le_add (hhit.hashBad_le input)
              (tsum_le_tsum fun r => mul_le_mul' le_rfl (ih r.1 r.2))
        _ = _ := by
            rw [mul_add, ← ENNReal.tsum_mul_left]
            exact congrArg _ (tsum_congr fun r => mul_left_comm _ _ _)

open scoped Classical in
/-- **Dropping a sampled seed's entries from the cache** costs at most `ε` per expected query of
the seed's shape, from the fixed cache. -/
theorem probEvent_sampled_cache_change_le {σ : Type} {sampler : ProbComp σ}
    {hit : HashInput → σ → Prop} {shape : HashInput → Prop} {ε : ℝ≥0∞}
    (hhit : ShapedGuessBound sampler hit shape ε) {α : Type} (computation : OracleComp OracleWorld α)
    (initial : σ → QueryCache HashSpec) (cache : QueryCache HashSpec)
    (hagree : ∀ s, AgreeOutside (fun input => hit input s) (initial s) cache) (event : α → Prop) :
    Pr{let x ← sampler >>= fun s => (simulateQ romImpl computation).run' (initial s)}[event x] ≤
      Pr{let x ← (simulateQ romImpl computation).run' cache}[event x] +
        ε * expectedSimulatedQueryCount romImpl (hashBad shape) computation cache := by
  calc _ ≤ ∑' s, Pr{let x ← sampler}[x = s] *
          (Pr{let x ← (simulateQ romImpl computation).run' cache}[event x] +
            Pr{let x ← (simulateQ romImpl (stopBefore (hashBad fun input => hit input s)
              computation)).run' cache}[x = none]) := by
        rw [OracleComp.prEvent_bind_eq_tsum]
        exact tsum_le_tsum fun s => mul_le_mul' le_rfl
          (probEvent_cache_change_le (fun input => hit input s) computation (initial s) cache
            (hagree s) event)
    _ = Pr{let x ← (simulateQ romImpl computation).run' cache}[event x] +
          Pr{let x ← sampler >>= fun s => (simulateQ romImpl (stopBefore (hashBad fun input => hit input s)
            computation)).run' cache}[x = none] := by
        rw [OracleComp.prEvent_bind_eq_tsum, ← tsum_add.symm.trans (tsum_congr fun s => (mul_add ..).symm)]
        simp only [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
    _ ≤ _ := add_le_add le_rfl (probOutput_stopBefore_le_expected hhit computation cache)

end leanXmss.Security.Seeded
end

end
