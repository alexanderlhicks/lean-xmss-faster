module

public import Proof.Base.ExpectedCount

section

@[expose] public section

/-!
# Counting selected queries

`counted selected` pairs a computation's result with the number of its queries that satisfy
`selected`. Simulated, it is the cost of the implementation charging one per selected query
(`simulate_withCost`); it leaves the result unchanged (`counted_forget`) and adds over a bind
(`counted_bind`). `Proof/Base/QueryBound.lean` counts hash queries with it.
-/

namespace leanXmss.Security.QueryCounting

open _root_.OracleComp OracleSpec ENNReal

variable {Index : Type} {spec : OracleSpec Index} {Result Next : Type}
  (selected : Index → Prop) [DecidablePred selected]

noncomputable def counted (computation : OracleComp spec Result) : OracleComp spec (Result × Nat) :=
  OracleComp.construct (fun result => pure (result, 0))
    (fun input _ next => do
      let answer ← liftM (spec.query input)
      let result ← next answer
      pure (result.1, (if selected input then 1 else 0) + result.2)) computation

theorem counted_pure (result : Result) : counted selected (pure result : OracleComp spec Result) = pure (result, 0) := rfl

theorem counted_query_bind (input : spec.Domain) (next : spec.Range input → OracleComp spec Result) :
    counted selected (liftM (spec.query input) >>= next) = (do
      let answer ← liftM (spec.query input)
      let result ← counted selected (next answer)
      pure (result.1, (if selected input then 1 else 0) + result.2)) := rfl

theorem simulate_withCost {α : Type _} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (computation : OracleComp spec α) :
    simulateQ impl (counted selected computation) =
      (simulateQ (impl.withAddCost (fun input => if selected input then 1 else (0 : Nat))) computation).run := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      simp only [counted_query_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, ih,
        WriterT.run_bind]
      simp [QueryImpl.withAddCost, QueryImpl.withCost,
        WriterT.run_bind, WriterT.run_liftM, WriterT.run_tell, map_eq_bind_pure_comp, bind_assoc]
      rfl

theorem counted_forget (computation : OracleComp spec Result) :
    Prod.fst <$> counted selected computation = computation := by
  induction computation using OracleComp.inductionOn with
  | pure result => simp only [counted_pure, map_pure]
  | query_bind input next ih =>
      simp only [counted_query_bind, map_bind, bind_pure_comp, Functor.map_map, ih]

theorem counted_bind (computation : OracleComp spec Result) (next : Result → OracleComp spec Next) :
    counted selected (computation >>= next) = (do
      let first ← counted selected computation
      let second ← counted selected (next first.1)
      pure (second.1, first.2 + second.2)) := by
  induction computation using OracleComp.inductionOn with
  | pure result => simp only [pure_bind, counted_pure, zero_add, Prod.mk.eta, bind_pure]
  | query_bind input continuation ih =>
      simp only [bind_assoc, counted_query_bind, ih, pure_bind, Nat.add_assoc]

/-- A computation with no selected query counts zero on every path. -/
theorem counted_of_isQueryBoundP_zero (computation : OracleComp spec Result)
    (h : IsQueryBoundP computation selected 0) :
    counted selected computation = (fun result => (result, 0)) <$> computation := by
  induction computation using OracleComp.inductionOn with
  | pure result => rfl
  | query_bind input next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hsel : ¬selected input := by simpa using h.1
      rw [counted_query_bind, map_bind]
      refine bind_congr fun answer => ?_
      rw [ih answer (by simpa [hsel] using h.2 answer)]
      simp [hsel]

/-- The expected number of selected queries of a simulated run is the expectation of the count. -/
theorem expectedSimulatedQueryCount_eq_counted {σ : Type}
    (implementation : QueryImpl spec (StateT σ ProbComp)) (computation : OracleComp spec Result)
    (s : σ) :
    expectedSimulatedQueryCount implementation selected computation s =
      ∑' r, Pr{let x ← (simulateQ implementation (counted selected computation)).run s}[x = r] *
        (r.1.2 : ℝ≥0∞) := by
  induction computation using OracleComp.inductionOn generalizing s with
  | pure value =>
      rw [expectedSimulatedQueryCount_pure, counted_pure, simulateQ_pure, StateT.run_pure,
        OracleComp.tsum_prEvent_pure_mul]
      simp
  | query_bind input next ih =>
      rw [expectedSimulatedQueryCount_query_bind_tsum, counted_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul]
      simp only [Nat.cast_add, mul_add, tsum_add, ENNReal.tsum_mul_right,
        OracleComp.tsum_prEvent_eq_one, one_mul, ← ih]
      congr 1
      split <;> simp

end leanXmss.Security.QueryCounting
end

end
