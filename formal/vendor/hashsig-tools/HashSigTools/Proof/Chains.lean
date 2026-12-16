module

public import HashSigTools.Fast.Chains
public import HashSigTools.Proof.Four

@[expose] public section

namespace FastKeccak.Chain

variable {α β : Type}

private theorem restore_eq (left : α → Bool) (f : α → β) (xs : List α) :
    restore left xs ((xs.filter left).map f) ((xs.filter (not ∘ left)).map f) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : left x <;> simp [restore, h, ih]

theorem grouped_eq (group : Nat → α → Bool) (run : List α → List β) (f : α → β)
    (h : ∀ xs, run xs = xs.map f) (bits : Nat) (xs : List α) :
    grouped group run bits xs = xs.map f := by
  induction bits generalizing xs with
  | zero => exact h _
  | succ n ih =>
    simp only [grouped, List.partition_eq_filter_filter, ih, restore_eq]

variable (template : Nat → Packed) (step : Packed → α → Nat → α)
  (batch : Four Packed → Four α → Nat → Nat → Four α)
  (hbatch : ∀ ts vs start count, batch ts vs start count =
    ts.zipWith (fun t v ↦ (List.range' start count).foldl (step t) v) vs)

private theorem advance_eq (stop pivot : Nat) (t : Packed) (x : Chain α)
    (hp : pivot ≤ stop) (hx : x.start ≤ pivot ∨ pivot = stop) :
    (List.range' pivot (stop - pivot)).foldl (step t) (advance step pivot t x) =
      advance step stop t x := by
  rcases hx with h | rfl
  · unfold advance
    rw [← List.foldl_append]
    have split : List.range' x.start (pivot - x.start) ++ List.range' pivot (stop - pivot) =
        List.range' x.start (stop - x.start) := by
      simpa only [Nat.add_sub_of_le h, show pivot - x.start + (stop - pivot) = stop - x.start by omega]
        using (List.range'_append_1 (s := x.start) (m := pivot - x.start) (n := stop - pivot))
    rw [split]
  · simp

include hbatch in
theorem finish4_eq (stop : Nat) (xs : Four (Chain α)) :
    finish4 template step batch stop xs = xs.map (finish template step stop) := by
  unfold finish4
  dsimp only
  rw [hbatch]
  simp only [Four.zipWith, Four.map, finish]
  congr 1 <;> apply advance_eq <;> omega

include hbatch in
theorem recover_eq (stop bits shift : Nat) (xs : List (Chain α)) :
    recover template step batch stop bits shift xs =
      xs.map (fun x ↦ (List.range' x.start (stop - x.start)).foldl (step (template x.index)) x.value) := by
  unfold recover
  exact grouped_eq _ _ (finish template step stop)
    (mapInFours_eq _ _ (finish4_eq template step batch hbatch stop)) _ _

end FastKeccak.Chain
