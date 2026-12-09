module

public import Proof.Spec.CountBlocks

@[expose] public section

/-!
# The calls of the verifier

A verification makes at most `verifyCalls = 120` calls of `π`, whatever `π` answers, and exactly
120 when it accepts: the digest, then, once the digits sum to `T`, the `V · (W − 1) − T = 69` steps
to the chain ends, the 18 calls of the leaf and the `H` nodes of the path, whatever root it reaches.
-/

namespace leanXmss.Spec

open Model Calls

/-- The calls of `π` of a verification that reaches the root: the digest, the chain steps from
digits of sum `T`, the leaf and the path. -/
def verifyCalls : ℕ := 1 + (V * (W - 1) - T) + 18 + H

theorem verifyCalls_eq : verifyCalls = 120 := by decide

namespace Calls

/-- The steps from digits below `W` to the chain ends. -/
theorem sum_sub_add_sum (x : List ℕ) (h : ∀ a ∈ x, a < W) :
    (x.map (W - 1 - ·)).sum + x.sum = x.length * (W - 1) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have ha := h a List.mem_cons_self
    have := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    have hW : W = 4 := rfl
    rw [hW] at ha this ⊢
    omega

/-- A sum over an indexed list of terms that depend on the index only. -/
theorem sum_map_zipIdx {α : Type} (l : List α) (g : ℕ → ℕ) :
    (l.zipIdx.map fun p ↦ g p.2).sum = ((List.range l.length).map g).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  simp

/-- The verifier: at most `verifyCalls` calls, and exactly `verifyCalls` when it accepts. -/
theorem runs_verify (pk m sig : Bytes) :
    Runs (verify pk m sig) fun b n ↦ n ≤ verifyCalls ∧ (b = true → n = verifyCalls) := by
  unfold verify
  split
  · exact Runs.pure _ ⟨Nat.zero_le _, fun h ↦ by cases h⟩
  · next hlen =>
    simp only [not_or, Decidable.not_not] at hlen
    obtain ⟨hpk, hm, hsig⟩ := hlen
    have hP : (pk.drop N).length ≤ PAD := by rw [List.length_drop, hpk]; decide
    refine (runs_digest _ hP hm (by rw [List.length_take, List.length_drop, hsig]; decide)).bind
      fun d n hn ↦ ?_
    dsimp only
    split
    · exact Runs.pure _ ⟨by rw [hn, verifyCalls_eq]; omega, fun h ↦ by cases h⟩
    · next hsum =>
      have hsum : (digits d).sum = T := Decidable.not_not.mp hsum
      have hv : ((sig.drop (4 + N)).take (V * N)).length = V * N := by
        rw [List.length_take, List.length_drop, hsig]
        decide
      have hpath : (sig.drop (4 + N + V * N)).length = H * N := by
        rw [List.length_drop, hsig]
        decide
      refine (Runs.mapM (Q := fun _ b ↦ b.length = N)
        (fun p ↦ W - 1 - (digits d).getD p.2 0) _ ?_).bind fun ends k hk ↦ ?_
      · rintro ⟨v, i⟩ hp
        exact runs_chain _ _ _ _ hP (chunks_mem_length V N (by decide) _ hv _
          (List.fst_mem_of_mem_zipIdx hp))
      have hends : ∀ x ∈ ends, x.length ≤ PAD := fun x hx ↦ (Forall₂.mem hk.1 x hx) ▸ N_le_PAD
      have hlen : ends.length = V := by
        rw [← hk.1.length_eq, List.length_zipIdx, chunks_length V N (by decide) _ hv]
      refine (runs_th_input _ hP (adrs_length _ _ _ _)).bind fun l j hj ↦
        (runs_climb _ _ hP hj.1 fun s hs ↦
          (chunks_mem_length H N (by decide) _ hpath s hs) ▸ N_le_PAD).bind fun _ c hc ↦
            Runs.pure _ ?_
      have hsteps : k = V * (W - 1) - T := by
        rw [hk.2, sum_map_zipIdx _ fun i ↦ W - 1 - (digits d).getD i 0,
          chunks_length V N (by decide) _ hv, ← digits_length d,
          map_range_getD_map (digits d) 0 (W - 1 - ·), digits_length]
        have := sum_sub_add_sum (digits d) (digits_lt d)
        rw [hsum, digits_length] at this
        omega
      have htotal : n + (k + (j + (c + 0))) = verifyCalls := by
        rw [hn, hsteps, hj.2, flatMap_pad_length ends hends, hlen, hc.2,
          chunks_length H N (by decide) _ hpath]
        decide
      exact ⟨htotal.le, fun _ ↦ htotal⟩

end Calls

end leanXmss.Spec
