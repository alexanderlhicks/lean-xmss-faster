module

public import Fast.SignChains
public import HashSigTools.Proof.Chain8

@[expose] public section

namespace leanXMSS.Fast.SignChains

open FastKeccak

variable (header : Packed) (stop : Nat → Nat)

private theorem finish_eq (x : Item) (n : Nat) (h : n ≤ stop x.2) :
    finish header stop n
      ((List.range' 0 n).foldl (chainStep (withHeight header x.2)) x.1, x.2) =
      finish header stop 0 x := by
  simp only [finish, Nat.sub_zero, ← List.foldl_append]
  rw [show List.range' 0 n ++ List.range' n (stop x.2 - n) = List.range' 0 (stop x.2) by
    simpa only [Nat.zero_add, Nat.add_sub_of_le h] using
      (List.range'_append_1 (s := 0) (m := n) (n := stop x.2 - n))]

private theorem finish4_eq (xs : Four Item) (n : Nat) (h : n ≤ common stop xs) :
    finish4 header stop n xs ((xs.map (fun x ↦ withHeight header x.2)).zipWith
      (fun t v ↦ (List.range' 0 n).foldl (chainStep t) v) (xs.map Prod.fst)) =
      xs.map (finish header stop 0) := by
  simp only [common, Nat.le_min] at h
  simp only [finish4, Four.zipWith, Four.map, finish_eq header stop _ _ h.1.1,
    finish_eq header stop _ _ h.1.2, finish_eq header stop _ _ h.2.1, finish_eq header stop _ _ h.2.2]

private theorem batch4_eq (xs : Four Item) :
    batch4 header stop xs = xs.map (finish header stop 0) := by
  unfold batch4
  dsimp only
  rw [Chain20.run_eq]
  exact finish4_eq _ _ _ _ (Nat.le_refl _)

private theorem batch8_eq (xs : Eight Item) :
    batch8 header stop xs = xs.map (finish header stop 0) := by
  unfold batch8
  dsimp only
  rw [Chain8.run_eq]
  simp only [Eight.map, Eight.zipWith, finish4_eq header stop xs.lo _ (Nat.min_le_left _ _),
    finish4_eq header stop xs.hi _ (Nat.min_le_right _ _)]

private theorem batches_eq (xs : List Item) :
    batches header stop xs = xs.map (finish header stop 0) := by
  induction xs using batches.induct header stop with
  | case1 a b c d e f g h rest ih => rw [batches, batch8_eq, ih]; rfl
  | case2 rest h =>
    rw [batches.eq_2 _ _ _ h, mapInFours_eq _ _ (batch4_eq header stop)]

/-- Sorting by index inverts any permutation of the addressed results,
since each index occurs just once in the original enumeration. -/
theorem restore (f : Item → Item) (idx : ∀ x, (f x).2 = x.2)
    (xs : List Node) (ys : List Item)
    (hp : ys.Perm (xs.zipIdx.map f)) :
    ys.mergeSort (fun a b ↦ a.2 ≤ b.2) = xs.zipIdx.map f := by
  have perm := (List.mergeSort_perm ys (fun a b ↦ a.2 ≤ b.2)).trans hp
  apply List.Perm.eq_of_pairwise (le := fun a b ↦ decide (a.2 ≤ b.2) = true) _ _ _ perm
  · intro a b ha hb hab hba
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (perm.subset ha)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    simp only [idx] at hab hba
    have he := Nat.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba)
    rw [List.mem_zipIdx_iff_getElem?, he] at hx
    rw [List.mem_zipIdx_iff_getElem?] at hy
    rw [Prod.ext (Option.some.inj (hx.symm.trans hy)) he]
  · apply List.pairwise_mergeSort
    · simp only [decide_eq_true_eq]; exact fun _ _ _ ↦ Nat.le_trans
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ ↦ Nat.le_total _ _
  · rw [List.pairwise_map]
    have h : (xs.zipIdx.map Prod.snd).Pairwise (· ≤ ·) := by
      rw [List.zipIdx_map_snd]
      exact List.pairwise_le_range' _
    simp only [idx, decide_eq_true_eq]
    exact List.pairwise_map.mp h

theorem run_eq (xs : List Node) :
    run header stop xs = xs.zipIdx.map fun x ↦ (finish header stop 0 x).1 := by
  unfold run
  dsimp only
  rw [batches_eq, mapInFours_eq _ _ (batch4_eq header stop), ite_self,
    restore (finish header stop 0) (fun _ ↦ rfl) xs _ ((List.mergeSort_perm _ _).map _), List.map_map]
  rfl

end leanXMSS.Fast.SignChains
