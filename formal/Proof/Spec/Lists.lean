module

public import Proof.Generic.HashSignatures
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# Lists

Facts on the list operations of the spec (`List.toChunks`, `List.range`, `List.zipIdx`) and on the
proofs' `sequenceFin` in `Id`.
-/

namespace leanXMSS.Spec

open HashSig.OverPermutation

theorem getD_eq_getElem' {α : Type} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- In `Id`, `sequenceFin` is the function it sequences. -/
theorem sequenceFin_id {α : Type} : ∀ {n : ℕ} (c : Fin n → Id α), sequenceFin (m := Id) c = c
  | 0, c => funext fun i ↦ i.elim0
  | n + 1, c => by
    funext i
    simp only [sequenceFin]
    rw [sequenceFin_id]
    show (if h : i.val = 0 then c 0 else c (Fin.succ ⟨i.val - 1, by omega⟩)) = c i
    split
    · next h => exact congrArg c (Fin.ext h.symm)
    · next h => exact congrArg c (Fin.ext (by simp; omega))

/-- The chunking loop: the chunk under way is completed, then the rest is chunked. -/
private theorem toChunks_go {α : Type} (n : ℕ) (hn : 0 < n) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)), acc₁.size ≤ n →
    List.toChunks.go n xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n - acc₁.size)) ::
        List.toChunks n (xs.drop (n - acc₁.size))
  | [], acc₁, acc₂, _ => by simp [List.toChunks.go, List.toChunks]
  | x :: xs, acc₁, acc₂, h => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [List.toChunks.go]
      split
      · next heq =>
        have heq' : acc₁.size = k + 1 := by simpa using heq
        rw [toChunks_go (k + 1) hn xs _ _ (by simp)]
        rw [heq', Nat.sub_self, List.take_zero, List.drop_zero, List.toChunks,
          toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
        · simp
        · exact Nat.succ_ne_zero k
      · next hne =>
        have hne' : acc₁.size ≠ k + 1 := by simpa using hne
        rw [toChunks_go (k + 1) hn xs _ _ (by simp; omega)]
        obtain ⟨j, hj⟩ : ∃ j, k + 1 - acc₁.size = j + 1 := ⟨k - acc₁.size, by omega⟩
        have hj' : k + 1 - (acc₁.size + 1) = j := by omega
        simp [hj, hj']

/-- A nonempty list in chunks: its first `n` elements, then the chunks of the rest. -/
theorem toChunks_eq_cons {α : Type} (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [List.toChunks, toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
    · simp
    · exact Nat.succ_ne_zero k

theorem chunks_eq_toChunks {α : Type} (xs : List α) (n : Nat) :
    chunks xs n = xs.toChunks n := by
  match xs, n with
  | [], n => simp [chunks, List.toChunks]
  | x :: tail, 0 => simp [chunks, List.toChunks]
  | x :: tail, n + 1 =>
    have h := leanXMSS.Spec.toChunks_eq_cons (n + 1) (Nat.succ_pos n) (x :: tail) (by simp)
    rw [h, chunks]
    simp only [List.take_succ_cons, List.drop_succ_cons]
    rw [chunks_eq_toChunks (tail.drop n) (n + 1)]
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  exact Nat.lt_succ_of_le (Nat.sub_le _ _)


/-- Lists of `n` elements, concatenated, in chunks of `n`. -/
theorem toChunks_flatMap {α β : Type} (n : ℕ) (hn : 0 < n) (f : β → List α)
    (hf : ∀ b, (f b).length = n) : ∀ L : List β, (L.flatMap f).toChunks n = L.map f
  | [] => by simp [List.toChunks]
  | b :: L => by
    have hne : (b :: L).flatMap f ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.flatMap_cons, List.length_append, hf, List.length_nil] at this
      omega
    rw [toChunks_eq_cons n hn _ hne, List.flatMap_cons, List.take_left' (hf b),
      List.drop_left' (hf b), toChunks_flatMap n hn f hf L, List.map_cons]

/-- A list of `c` chunks of `n` elements in chunks. -/
theorem toChunks_mul {α : Type} (n : ℕ) (hn : 0 < n) : ∀ (c : ℕ) (l : List α), l.length = c * n →
    l.toChunks n = (List.range c).map fun i ↦ (l.drop (i * n)).take n
  | 0, l, hl => by
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simp [List.toChunks]
  | c + 1, l, hl => by
      have hne : l ≠ [] := by
        rintro rfl
        simp at hl
        omega
      rw [toChunks_eq_cons n hn l hne, toChunks_mul n hn c (l.drop n) (by
        rw [List.length_drop, hl, Nat.succ_mul, Nat.add_sub_cancel]), List.range_succ_eq_map]
      simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- The chunks of a list make the list. -/
theorem flatten_toChunks {α : Type} (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (l : List α), l.length ≤ k → (l.toChunks n).flatten = l
  | 0, l, hl => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [List.toChunks]
  | k + 1, l, hl => by
    by_cases h0 : l = []
    · subst h0; simp [List.toChunks]
    · have hne := h0
      rw [toChunks_eq_cons n hn l hne, List.flatten_cons,
        flatten_toChunks n hn k _ (by rw [List.length_drop]; have := List.length_pos_iff.mpr hne; omega),
        List.take_append_drop]

/-- A list of `c * n` elements has `c` chunks of `n`. -/
theorem toChunks_length {α : Type} (n : ℕ) (hn : 0 < n) (c : ℕ) (l : List α)
    (hl : l.length = c * n) : (l.toChunks n).length = c := by
  rw [toChunks_mul n hn c l hl, List.length_map, List.length_range]

/-- Each chunk of a list of `c * n` elements has `n`. -/
theorem toChunks_getD_length {α : Type} (n : ℕ) (hn : 0 < n) (c : ℕ) (l : List α)
    (hl : l.length = c * n) {i : ℕ} (hi : i < c) : ((l.toChunks n).getD i []).length = n := by
  rw [toChunks_mul n hn c l hl, getD_eq_getElem' (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range, List.length_take, List.length_drop, hl]
  have : (i + 1) * n ≤ c * n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  omega

/-- A list of `n` elements is the list of its elements at the indices below `n`. -/
theorem ofFn_getD {α : Type} {n : ℕ} (L : List α) (d : α) (h : L.length = n) :
    List.ofFn (fun i : Fin n ↦ L.getD i.val d) = L := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 ↦ ?_
  simp [h2]

/-- A list on `0 … n - 1` as a list on `Fin n`. -/
theorem map_range_eq_ofFn {α : Type} {n : ℕ} (g : ℕ → α) (f : Fin n → α)
    (h : ∀ i : Fin n, g i.val = f i) : (List.range n).map g = List.ofFn f := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact h ⟨i, by simpa using h2⟩

/-- The indexed list of a list given by a function on `0 … n - 1`. -/
theorem zipIdx_map_range {α : Type} (g : ℕ → α) (n : ℕ) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i ↦ (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- The sum of a list on `0 … n - 1` is the sum over `Fin n`. -/
theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

end leanXMSS.Spec
