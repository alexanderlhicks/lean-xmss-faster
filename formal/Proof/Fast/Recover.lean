module

public import Fast.Recover
public import Proof.Fast.SignChains
public import HashSigTools.Proof.Chains

@[expose] public section

namespace leanXMSS.Fast.Recover

open FastKeccak SignChains

private theorem select_eq (i : Nat) (x : Nat × Node) (v : Node) :
    select i x v = if i ≤ x.1 then x.2 else v := by
  by_cases h : i ≤ x.1 <;> simp [select, mask, h]

/-- Only steps in the intersection of the batch interval and the chain's
remaining suffix contribute to a lane. -/
private def suffix (i n : Nat) (t : Packed) (x : (Nat × Node) × Node) : Node :=
  (List.range' (max i x.1.1) (i + n - max i x.1.1)).foldl (chainStep t) (select i x.1 x.2)

private theorem suffix_zero (i : Nat) (t : Packed) (x : Nat × Node) (v : Node) :
    suffix i 0 t (x, v) = select i x v := by
  simp [suffix, Nat.sub_eq_zero_of_le (Nat.le_max_left i x.1)]

private theorem suffix_succ (i n : Nat) (t : Packed) (x : Nat × Node) (v : Node) :
    suffix (i + 1) n t (x, chainStep t (select i x v) i) = suffix i (n + 1) t (x, v) := by
  simp only [suffix, select_eq]
  by_cases h : i < x.1
  · rw [ite_eq_left (show i + 1 ≤ x.1 from h), ite_eq_left (Nat.le_of_lt h),
      Nat.max_eq_right h, Nat.max_eq_right (Nat.le_of_lt h), show i + 1 + n = i + (n + 1) by omega]
  · rw [ite_eq_right (show ¬i + 1 ≤ x.1 from h), Nat.max_eq_left (show x.1 ≤ i + 1 by omega),
      Nat.max_eq_left (show x.1 ≤ i by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      List.range'_succ, List.foldl_cons]

private theorem loop_eq (ts : Eight Packed) (inputs : Eight (Nat × Node)) (i n : Nat)
    (w : Eight.Wide) :
    loop (Eight.interleave ts) inputs i n w =
      ts.zipWith (suffix i n) (inputs.zipWith Prod.mk (Chain8.digests w)) := by
  induction n generalizing i w with
  | zero => simp only [loop, Eight.zipWith, Four.zipWith, suffix_zero]
  | succ n ih =>
    have step (vs : Eight Node) : Chain8.digests (Chain8.nextState (Eight.interleave ts) vs i) =
        ts.zipWith (fun t v ↦ chainStep t v i) vs := by
      change Chain8.run ts vs i 1 = _
      rw [Chain8.run_eq]
      rfl
    simp only [loop, ih, step, Eight.zipWith, Four.zipWith, suffix_succ]

variable (header : Packed) (start : Nat → Nat) (stop : Nat)

private theorem finish_eq (i : Nat) (x : Item) (v : Node)
    (hs : i ≤ start x.2) (he : i ≤ stop) :
    (suffix i (stop - i) (withHeight header x.2) ((start x.2, x.1), v), x.2) =
      single header start stop x := by
  simp only [suffix, single, Nat.max_eq_right hs, Nat.add_sub_of_le he, select_eq, ite_eq_left hs]

private theorem batch4_eq (xs : Four Item) :
    batch4 header start stop xs = xs.map (single header start stop) := by
  unfold batch4
  dsimp only
  rw [Chain.finish4_eq _ _ _ Chain20.run_eq]
  rfl

private theorem batch8_eq (xs : Eight Item) :
    batch8 header start stop xs = xs.map (single header start stop) := by
  simp only [batch8, loop_eq, Eight.map, Eight.zipWith, Four.map, Four.zipWith, earliest]
  have minimum (a b c : Nat) : min a b ≤ c ↔ a ≤ c ∨ b ≤ c := by omega
  congr 2 <;> apply finish_eq <;> simp [minimum]

private theorem batches_eq (xs : List Item) :
    batches header start stop xs = xs.map (single header start stop) := by
  induction xs using batches.induct header start stop with
  | case1 a b c d e f g h rest ih => rw [batches, batch8_eq, ih]; rfl
  | case2 rest h =>
    rw [batches.eq_2 _ _ _ _ h, mapInFours_eq _ _ (batch4_eq header start stop)]

private theorem bucket_perm (bs : Array (List Item)) (x : Item) (i : Nat) (hi : i < bs.size) :
    (bs.modify i (x :: ·)).toList.flatten.Perm (x :: bs.toList.flatten) := by
  have h : i < bs.toList.length := by simpa
  rw [Array.toList_modify, List.modify_eq_take_cons_drop h, List.flatten_append,
    List.flatten_cons, List.cons_append]
  have e := List.take_append_drop i bs.toList
  rw [List.drop_eq_getElem_cons h] at e
  have ef := congrArg List.flatten e
  rw [List.flatten_append, List.flatten_cons] at ef
  rw [← ef]
  exact List.perm_middle

private theorem group_perm (xs : List Item) : (group start xs).Perm xs := by
  let put := fun (bs : Array (List Item)) (x : Item) ↦
    bs.modify (min (start x.2) 15) (x :: ·)
  have aux (bs : Array (List Item)) (h : bs.size = 16) :
      (xs.foldl put bs).toList.flatten.Perm (xs ++ bs.toList.flatten) := by
    induction xs generalizing bs with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply (ih (put bs x) (by simp [put, h])).trans
      apply (List.Perm.append_left xs (bucket_perm bs x _ (by omega))).trans
      exact List.perm_middle
  simpa [group, put] using aux (Array.replicate 16 []) (by simp)

private theorem scatter_size (out : Array Node) (ys : List Item) :
    (scatter out ys).size = out.size := by
  induction ys generalizing out with
  | nil => rfl
  | cons x ys ih =>
    change (scatter (out.setIfInBounds x.2 x.1) ys).size = _
    rw [ih, Array.size_setIfInBounds]

private theorem scatter_get (out : Array Node) (ys : List Item) (i : Nat) (v : Node)
    (hi : i < out.size) (hx : (v, i) ∈ ys ∨ out[i]? = some v)
    (hu : ∀ x ∈ ys, x.2 = i → x.1 = v) :
    (scatter out ys)[i]? = some v := by
  induction ys generalizing out with
  | nil => exact hx.resolve_left (by simp)
  | cons x ys ih =>
    apply ih (out.setIfInBounds x.2 x.1) (by simpa) _ (fun y hy ↦ hu y (by simp [hy]))
    rw [Array.getElem?_setIfInBounds]
    by_cases h : x.2 = i
    · exact .inr (by simp [h, hi, hu x (by simp) h])
    · have ne : (v, i) ≠ x := fun e ↦ h (by rw [← e])
      simpa [h, ne] using hx

theorem run_eq (xs : List Node) :
    run header start stop xs = xs.zipIdx.map fun x ↦ (single header start stop x).1 := by
  unfold run
  dsimp only
  rw [batches_eq]
  let f := single header start stop
  have perm := (group_perm start xs.zipIdx).map f
  apply List.ext_getElem (by simp [scatter_size])
  intro i hi hj
  rw [List.getElem_map]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, Array.getElem?_toList]
  have h : i < xs.length := by simpa using hj
  have hm : (xs[i], i) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
  rw [List.getElem_zipIdx, Nat.zero_add]
  apply scatter_get _ _ _ _ (by simpa) (.inl (perm.symm.subset (List.mem_map_of_mem hm)))
  intro x hx he
  obtain ⟨⟨a, j⟩, ha, rfl⟩ := List.mem_map.mp (perm.subset hx)
  change j = i at he
  subst j
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem h] at ha
  rw [Option.some.inj ha]
  rfl

end leanXMSS.Fast.Recover
