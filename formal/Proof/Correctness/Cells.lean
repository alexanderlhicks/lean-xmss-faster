module

public import Proof.Signing.Rom

@[expose] public section

set_option linter.constructorNameAsVariable false

/-!
# A potential of the random oracles' cache

A potential of the cache of the two random oracles that grows by at most `δ` in the mean at a fresh
Keccak-256 query, and not at a SHAKE256 query, grows by at most `q · δ` in the mean along a run of at
most `q` hash queries (`tsum_potential`).

Cells of Keccak-256 inputs: a cell `k` is the inputs `pt k j`, `j < B k`; a cached answer `u` at a
point of the cell weighs `g k (some u)`, an uncached point `g k none`. The weight of a cell with a cached
point is the product over its points; the potential of a cache is the sum over the cells. When the
mean weight of a fresh answer is at most the weight of an uncached point, the potential grows in the
mean by at most the weight of an untouched cell at each hash query, so a run of `q` hash queries ends
with a full cell (every point cached, of weight at least one) with probability at most `q · δ`
(`prEvent_full_le`), `δ` a bound on the weight of an untouched cell.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Correctness

open Model Transfer Transfer.SufCma Spec Spec.Gen HashSig

/-- The oracles of the random-oracle game: coins and the two random oracles. -/
abbrev RoWorld := World HashOutput XofOutput

/-- The two random oracles answered lazily. -/
noncomputable abbrev roImpl := (RoSpec HashOutput XofOutput).romImpl

/-- One for a hash query, none for a coin. -/
def hashCallW : RoWorld.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

section Potential

variable {α : Type}

/-- The mean of the potential after one query of the run. -/
theorem tsum_step_le (Φ : Cache → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ (t : Bytes) (c : Cache), c (.inl t) = none →
      ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
        Φ (c.cacheQuery (.inl t) u) ≤ Φ c + δ)
    (hxof : ∀ (t : Bytes) (c : Cache) (u : XofOutput), Φ (c.cacheQuery (.inr t) u) = Φ c)
    (t : RoWorld.Domain) (c : Cache) :
    ∑' w, Pr{let y ← (roImpl t).run c}[y = w] * Φ w.2 ≤ Φ c + hashCallW t * δ := by
  rcases t with n | s
  · rw [roSim.run_apply_inl, tsum_prEvent_map_mul]
    simp only [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, hashCallW, Nat.cast_zero,
      zero_mul, add_zero, le_refl]
  · rw [romImpl_inr_run]
    rcases h : c s with _ | u
    · rw [roStep_of_none h, tsum_prEvent_bind_mul]
      simp only [tsum_prEvent_pure_mul, hashCallW, Nat.cast_one, one_mul]
      rcases s with t | t
      · exact hstep t c h
      · simp only [hxof, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
        exact le_self_add
    · rw [roStep_of_some h, tsum_prEvent_pure_mul]
      exact le_self_add

/-- **A potential along a run**: one that grows by at most `δ` in the mean at a fresh hash query
grows by at most `q · δ` in the mean along a run of at most `q` hash queries. -/
theorem tsum_potential (Φ : Cache → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ (t : Bytes) (c : Cache), c (.inl t) = none →
      ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
        Φ (c.cacheQuery (.inl t) u) ≤ Φ c + δ)
    (hxof : ∀ (t : Bytes) (c : Cache) (u : XofOutput), Φ (c.cacheQuery (.inr t) u) = Φ c)
    (X : OracleComp RoWorld α) :
    ∀ (q : ℕ) (c : Cache), QueryCostAtMost X hashCallW q →
      ∑' o, Pr{let y ← (simulateQ roImpl X).run c}[y = o] * Φ o.2 ≤
        Φ c + q * δ := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro q c _
    simp only [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
    exact le_self_add
  | query_bind t k ih =>
    intro q c hq
    rw [isWeightBound_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [tsum_prEvent_bind_mul]
    calc ∑' w, Pr{let y ← (roImpl t).run c}[y = w] *
          ∑' z, Pr{let y ← (simulateQ roImpl (k w.1)).run w.2}[y = z] * Φ z.2
        ≤ ∑' w, Pr{let y ← (roImpl t).run c}[y = w] *
            (Φ w.2 + ((q - hashCallW t : ℕ) : ℝ≥0∞) * δ) :=
          tsum_le_tsum fun w ↦ mul_le_mul' le_rfl (ih w.1 _ w.2 (hq.2 w.1))
      _ = (∑' w, Pr{let y ← (roImpl t).run c}[y = w] * Φ w.2) +
            ((q - hashCallW t : ℕ) : ℝ≥0∞) * δ := by
          simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      _ ≤ (Φ c + (hashCallW t : ℝ≥0∞) * δ) + ((q - hashCallW t : ℕ) : ℝ≥0∞) * δ :=
          add_le_add (tsum_step_le Φ δ hstep hxof t c) le_rfl
      _ = Φ c + q * δ := by
          rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hq.1]

end Potential

section Cells

variable {Cell : Type} (pt : Cell → ℕ → Bytes) (B : Cell → ℕ) (g : Cell → Option (BitVec 256) → ℝ≥0∞)

/-- The cache holds an answer at a point of the cell. -/
def Touched (c : Cache) (k : Cell) : Prop := ∃ j < B k, c (.inl (pt k j)) ≠ none

open Classical in
/-- The weight of a cell in a cache: the product of the weights of its points, if one is cached. -/
noncomputable def cellWeight (c : Cache) (k : Cell) : ℝ≥0∞ :=
  if Touched pt B c k then ∏ j ∈ Finset.range (B k), g k (c (.inl (pt k j))) else 0

/-- The potential of a cache: the weights of its cells. -/
noncomputable def cellPotential (c : Cache) : ℝ≥0∞ := ∑' k, cellWeight pt B g c k

/-- Every point of the cell is cached, with weight at least one. -/
def Full (c : Cache) (k : Cell) : Prop :=
  0 < B k ∧ ∀ j < B k, c (.inl (pt k j)) ≠ none ∧ 1 ≤ g k (c (.inl (pt k j)))

theorem cellWeight_congr {c c' : Cache} (k : Cell)
    (h : ∀ j < B k, c' (.inl (pt k j)) = c (.inl (pt k j))) :
    cellWeight pt B g c' k = cellWeight pt B g c k := by
  have h1 : Touched pt B c' k ↔ Touched pt B c k := by
    constructor <;> rintro ⟨j, hj, hne⟩
    · exact ⟨j, hj, by rwa [h j hj] at hne⟩
    · exact ⟨j, hj, by rwa [h j hj]⟩
  have h2 : ∏ j ∈ Finset.range (B k), g k (c' (.inl (pt k j))) =
      ∏ j ∈ Finset.range (B k), g k (c (.inl (pt k j))) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]
  classical
  unfold cellWeight
  rw [h2]
  exact if_congr h1 rfl rfl

theorem cellWeight_cacheQuery_of_not_mem (c : Cache) (t : Bytes) (u : BitVec 256) (k : Cell)
    (h : ∀ j < B k, pt k j ≠ t) :
    cellWeight pt B g (c.cacheQuery (.inl t) u) k = cellWeight pt B g c k :=
  cellWeight_congr pt B g k fun j hj ↦
    QueryCache.cacheQuery_of_ne (t := (.inl t : Bytes ⊕ Bytes)) c u
      fun he ↦ h j hj (Sum.inl.inj he)

/-- A SHAKE256 answer leaves the potential. -/
theorem cellPotential_cacheQuery_inr (c : Cache) (t : Bytes) (u : XofOutput) :
    cellPotential pt B g (c.cacheQuery (.inr t) u) = cellPotential pt B g c :=
  tsum_congr fun k ↦ cellWeight_congr pt B g k fun j _ ↦
    QueryCache.cacheQuery_of_ne (t := (.inr t : Bytes ⊕ Bytes)) c u (by simp)

/-- A fresh hash query raises the potential by at most `δ` in the mean. -/
theorem cellPotential_step (δ : ℝ≥0∞)
    (hinj : ∀ k k' j j', j < B k → j' < B k' → pt k j = pt k' j' → k = k' ∧ j = j')
    (hmart : ∀ k, ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
      g k (some u) ≤ g k none)
    (hbase : ∀ k, 0 < B k → g k none ^ B k ≤ δ)
    (t : Bytes) (c : Cache) (ht : c (.inl t) = none) :
    ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
        cellPotential pt B g (c.cacheQuery (.inl t) u) ≤ cellPotential pt B g c + δ := by
  classical
  by_cases hcell : ∃ k j, j < B k ∧ pt k j = t
  · obtain ⟨k₀, j₀, hj₀, rfl⟩ := hcell
    have hother : ∀ (u : BitVec 256) (k : Cell), k ≠ k₀ →
        cellWeight pt B g (c.cacheQuery (.inl (pt k₀ j₀)) u) k = cellWeight pt B g c k :=
      fun u k hk ↦ cellWeight_cacheQuery_of_not_mem pt B g c (pt k₀ j₀) u k
        fun j hj h ↦ hk (hinj k k₀ j j₀ hj hj₀ h).1
    set P : ℝ≥0∞ := ∏ j ∈ (Finset.range (B k₀)).erase j₀, g k₀ (c (.inl (pt k₀ j))) with hP
    have hnew : ∀ u : BitVec 256, cellWeight pt B g (c.cacheQuery (.inl (pt k₀ j₀)) u) k₀ =
        g k₀ (some u) * P := by
      intro u
      have htouched : Touched pt B (c.cacheQuery (.inl (pt k₀ j₀)) u) k₀ :=
        ⟨j₀, hj₀, by rw [QueryCache.cacheQuery_self]; simp⟩
      unfold cellWeight
      rw [ite_eq_left htouched, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj₀),
        QueryCache.cacheQuery_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjne := Finset.ne_of_mem_erase hj
      have hjB := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
      rw [QueryCache.cacheQuery_of_ne (t := .inl (pt k₀ j₀)) c u
        (fun h ↦ hjne (hinj k₀ k₀ j j₀ hjB hj₀ (Sum.inl.inj h)).2)]
    have hprod : ∏ j ∈ Finset.range (B k₀), g k₀ (c (.inl (pt k₀ j))) = g k₀ none * P := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj₀), ht]
    have hold : g k₀ none * P ≤ cellWeight pt B g c k₀ + δ := by
      by_cases htc : Touched pt B c k₀
      · unfold cellWeight
        rw [ite_eq_left htc, hprod]
        exact le_self_add
      · have hall : ∀ j ∈ Finset.range (B k₀), g k₀ (c (.inl (pt k₀ j))) = g k₀ none := by
          intro j hj
          have : c (.inl (pt k₀ j)) = none := by
            by_contra h
            exact htc ⟨j, Finset.mem_range.mp hj, h⟩
          rw [this]
        rw [← hprod, Finset.prod_congr rfl hall, Finset.prod_const, Finset.card_range]
        exact (hbase k₀ (Nat.zero_lt_of_lt hj₀)).trans le_add_self
    set R : ℝ≥0∞ := ∑' k, if k = k₀ then 0 else cellWeight pt B g c k with hR
    have hΦ : cellPotential pt B g c = cellWeight pt B g c k₀ + R :=
      tsum_eq_add_tsum_ite k₀
    have hΦ' : ∀ u : BitVec 256, cellPotential pt B g (c.cacheQuery (.inl (pt k₀ j₀)) u) =
        g k₀ (some u) * P + R := by
      intro u
      unfold cellPotential
      rw [tsum_eq_add_tsum_ite k₀, hnew u]
      congr 1
      refine tsum_congr fun k ↦ ?_
      split_ifs with hk
      · rfl
      · exact hother u k hk
    calc ∑' u : BitVec 256, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
          cellPotential pt B g (c.cacheQuery (.inl (pt k₀ j₀)) u)
        = ∑' u : BitVec 256, (Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
            g k₀ (some u) * P + Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] * R) :=
          tsum_congr fun u ↦ by rw [hΦ' u, mul_add, mul_assoc]
      _ = (∑' u : BitVec 256, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
            g k₀ (some u)) * P + R := by
          rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
            tsum_prEvent_eq_one, one_mul]
      _ ≤ g k₀ none * P + R := add_le_add (mul_le_mul' (hmart k₀) le_rfl) le_rfl
      _ ≤ cellWeight pt B g c k₀ + δ + R := add_le_add hold le_rfl
      _ = cellPotential pt B g c + δ := by rw [hΦ, add_right_comm]
  · have hsame : ∀ u, cellPotential pt B g (c.cacheQuery (.inl t) u) = cellPotential pt B g c :=
      fun u ↦ tsum_congr fun k ↦ cellWeight_cacheQuery_of_not_mem pt B g c t u k
        fun j hj h ↦ hcell ⟨k, j, hj, h⟩
    simp only [hsame, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    exact le_self_add

/-- A full cell weighs at least one. -/
theorem one_le_cellPotential_of_full (c : Cache) (k : Cell) (h : Full pt B g c k) :
    1 ≤ cellPotential pt B g c := by
  classical
  have htouched : Touched pt B c k := ⟨0, h.1, (h.2 0 h.1).1⟩
  have hprod : 1 ≤ ∏ j ∈ Finset.range (B k), g k (c (.inl (pt k j))) :=
    Finset.prod_induction _ (fun x : ℝ≥0∞ ↦ 1 ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun j hj ↦ (h.2 j (Finset.mem_range.mp hj)).2
  calc 1 ≤ cellWeight pt B g c k := by
        unfold cellWeight
        rwa [ite_eq_left htouched]
    _ ≤ cellPotential pt B g c := le_tsum _ k

/-- The empty cache has no potential. -/
theorem cellPotential_empty : cellPotential pt B g (∅ : Cache) = 0 := by
  classical
  unfold cellPotential
  rw [tsum_eq_zero_iff]
  intro k
  unfold cellWeight
  rw [ite_eq_right]
  rintro ⟨j, -, hne⟩
  simp at hne

/-- **A full cell is unlikely**: a run of at most `q` hash queries from the empty cache ends with a
full cell with probability at most `q · δ`. -/
theorem prEvent_full_le {α : Type} (δ : ℝ≥0∞)
    (hinj : ∀ k k' j j', j < B k → j' < B k' → pt k j = pt k' j' → k = k' ∧ j = j')
    (hmart : ∀ k, ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
      g k (some u) ≤ g k none)
    (hbase : ∀ k, 0 < B k → g k none ^ B k ≤ δ)
    (X : OracleComp RoWorld α) (q : ℕ) (hq : QueryCostAtMost X hashCallW q) :
    Pr{let o ← (simulateQ roImpl X).run ∅}[∃ k, Full pt B g o.2 k] ≤ q * δ := by
  refine (prEvent_le_tsum_prEvent_mul_cost _ _ (fun o ↦ cellPotential pt B g o.2)
    fun o ⟨k, hk⟩ ↦ one_le_cellPotential_of_full pt B g o.2 k hk).trans ?_
  have h := tsum_potential (cellPotential pt B g) δ
    (fun t c ht ↦ cellPotential_step pt B g δ hinj hmart hbase t c ht)
    (fun t c u ↦ cellPotential_cacheQuery_inr pt B g c t u) X q ∅ hq
  rwa [cellPotential_empty, zero_add] at h

end Cells

end leanXMSS.Correctness
