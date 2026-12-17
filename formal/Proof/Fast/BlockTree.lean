module

public import Fast.BlockTree
public import Proof.Fast.Tree
public import Proof.Fast.LeafSource
public import HashSigTools.Proof.Tree8

@[expose] public section

namespace leanXMSS.Fast.BlockTree

open Spec FastKeccak

private theorem level_eq (header : Packed) (first z : Nat) (low : Array Node) :
    Tree8.level (block header first z) low =
      (parentLevel (withHeight header z) (first / 2 ^ z) low).toArray := by
  rw [parentLevel_eq]
  rfl

private theorem source_eq (P S : Bytes) (first : Nat) :
    Tree8.read (2^7) (LeafBatch.treeSource P S first) = LeafBatch.generate P S first (2^CACHED) := by
  rw [LeafBatch.treeSource_eq]
  unfold LeafBatch.generate
  rw [Tree8.read_leaves _ (wotsPkNode P S) (fun i ↦ LeafBatch.run8_eq P S (Tree8.indices i)),
    LeafBatch.generate8_eq]
  rfl

private theorem rows_succ (header : Packed) (first h z : Nat) (low : Array Node) :
    let levels := rows header first h z low
    rows header first (h+1) z low = levels ++
      [(parentLevel (withHeight header (z+h+1)) (first / 2 ^ (z+h+1))
        (levels.getLastD #[])).toArray] := by
  induction h generalizing z low with
  | zero => rfl
  | succ h ih =>
    dsimp only
    rw [rows.eq_2 header first z low (h+1), ih, rows.eq_2 header first z low h]
    have last (a : Array Node) :
        (low :: rows header first h (z+1) a).getLastD #[] =
          (rows header first h (z+1) a).getLastD #[] := by
      cases h <;> rw [rows, List.getLastD_cons, List.getLastD_cons, List.getLastD_cons]
    rw [last, show z+1+h+1 = z+(h+1)+1 by omega]
    rfl

private theorem rows_eq (header : Packed) (first h : Nat) (low : Array Node) :
    rows header first h 0 low = merkleNodes header first h low := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [rows_succ, merkleNodes]
    simp only [ih, Nat.zero_add]

private theorem retain_eq (header : Packed) (first n z : Nat) (low : Array Node) :
    Tree8.model true (block header first) (fun _ ↦ 0) retain (rows header first 3 (z+n))
      n z low = rows header first (n+3) z low := by
  induction n generalizing z low with
  | zero => rfl
  | succ n ih =>
    rw [Tree8.model, show z + (n+1) = z+1+n by omega, ih, level_eq, rows.eq_2 header first z low (n+3)]
    simp only [retain, Array.toArray_toList, ↓reduceIte]

theorem full_eq (P S : Bytes) (first : Nat) :
    full P S first = merkleNodes (singleInit (treePrefix P).toArray) first CACHED
      (LeafBatch.generate P S first (2^CACHED)).toArray := by
  unfold full
  rw [Tree8.build_eq, source_eq, ← rows_eq]
  exact retain_eq _ _ 7 0 _

private theorem path_cons (pick : Nat → Nat) (h z : Nat) (low : Array Node)
    (tail : List (Array Node)) :
    path pick (h+1) z (low :: tail) =
      save [] low[pick z]? (path pick h (z+1) tail) := by
  simp only [path, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, nodeAt, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, Nat.zero_add, save,
    show ∀ i, i.succ + z = i + (z+1) from fun i ↦ by omega]

private theorem save_eq (header : Packed) (first : Nat) (pick : Nat → Nat)
    (n z : Nat) (low : Array Node) :
    Tree8.model false (block header first) pick save
      (fun a ↦ path pick 3 (z+n) (rows header first 2 (z+n) a)) n z low =
        path pick (n+3) z (rows header first (n+3) z low) := by
  induction n generalizing z low with
  | zero => rfl
  | succ n ih =>
    rw [Tree8.model, show z + (n+1) = z+1+n by omega, ih, level_eq,
      rows.eq_2 header first z low (n+3), path_cons]
    rfl

theorem opening_eq (P S : Bytes) (first : Nat) (pick : Nat → Nat) :
    opening P S first pick = path pick CACHED 0 (full P S first) := by
  unfold opening
  rw [Tree8.build_eq, source_eq, full_eq, ← rows_eq]
  exact save_eq _ _ _ 7 0 _

private theorem subtree_eq (P S : Bytes) (header : Packed) (first h : Nat) :
    subtree P S header first h =
      rows header first h 0 (LeafBatch.generate P S first (2^h)).toArray := by
  unfold subtree
  split
  · subst h
    rw [Tree8.build_eq, LeafBatch.treeSource_eq,
      Tree8.read_leaves _ (wotsPkNode P S) (fun i ↦ LeafBatch.run8_eq P S (Tree8.indices i)),
      LeafBatch.generate, LeafBatch.generate8_eq]
    exact retain_eq _ _ 2 0 _
  · rw [LeafBatch.generateTree_eq]

private theorem toArray_append (x y : List Node) :
    (x ++ y).toArray = x.toArray ++ y.toArray := by simp

attribute [local irreducible] parentHash in
/-- An even number of children on the left means no pair straddles the join. -/
private theorem parents_append (header : Packed) (z base n : Nat) (a b : Array Node)
    (ha : a.size = n * 2) :
    parentLevel (withHeight header z) base (a ++ b) =
      parentLevel (withHeight header z) base a ++
      parentLevel (withHeight header z) (base + n) b := by
  simp only [parentLevel_eq, Array.size_append, show (a.size + b.size) / 2 = n + b.size / 2 by omega,
    show a.size / 2 = n by omega, List.range_add, List.map_append, List.map_map,
    Function.comp_def, Array.getD_eq_getD_getElem?]
  refine congr (congrArg (fun xs : List Node ↦ (xs ++ ·)) ?_) ?_
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [Array.getElem?_append_left (by omega), Array.getElem?_append_left (by omega)]
  · apply List.map_congr_left
    intro i _
    rw [Array.getElem?_append_right (by omega), Array.getElem?_append_right (by omega),
      show 2 * (n + i) - a.size = 2 * i by omega,
      show 2 * (n + i) + 1 - a.size = 2 * i + 1 by omega, Nat.add_assoc]

/-- At height z each of the k completed subtrees has 2^h nodes left.
The next subtree's global origin is unchanged as we move up a level. -/
private theorem rows_append (header : Packed) (first k h z : Nat) (a b : Array Node)
    (ha : a.size = k * 2^h) :
    rows header first h z (a ++ b) =
      List.zipWith (· ++ ·) (rows header first h z a)
        (rows header (first + k * 2^(h+z)) h z b) := by
  induction h generalizing z a b with
  | zero => rfl
  | succ h ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at ha
    have shift : (first + k * 2^(h+1+z)) / 2^(z+1) =
        first / 2^(z+1) + k * 2^h := by
      rw [show h+1+z = h+(z+1) by omega, Nat.pow_add, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    rw [rows, rows, rows, List.zipWith_cons_cons, parents_append _ _ _ _ _ _ ha,
      toArray_append]
    rw [shift, show h+1+z = h+(z+1) by omega, ih]
    rw [List.size_toArray, parentLevel_eq, List.length_map, List.length_range]
    omega

private theorem collect_eq (P S : Bytes) (header : Packed) (first h n : Nat) :
    collect h (schedule P S header first h n) =
      rows header first h 0 (LeafBatch.generate P S first (n * 2^h)).toArray := by
  induction n with
  | zero =>
    simp only [schedule, collect, Nat.zero_mul, LeafBatch.generate_eq, List.range_zero,
      List.map_nil]
    suffices ∀ z, rows header first h z #[] = List.replicate (h+1) #[] from (this 0).symm
    induction h with
    | zero => intro z; rfl
    | succ h ih => intro z; simp [rows, parentLevel_eq, ih, List.replicate]
  | succ n ih =>
    have size : (LeafBatch.generate P S first (n * 2^h)).toArray.size = n * 2^h := by
      rw [LeafBatch.generate_eq, List.size_toArray, List.length_map, List.length_range]
    have split : LeafBatch.generate P S first ((n+1)*2^h) =
        LeafBatch.generate P S first (n*2^h) ++ LeafBatch.generate P S (first + n*2^h) (2^h) := by
      simp only [LeafBatch.generate, LeafBatch.generate8_eq, Nat.succ_mul, ← List.map_append]
      rw [show first + n * 2^h = first + 1 * (n * 2^h) by rw [Nat.one_mul], List.range'_append]
    rw [schedule, collect, ih, split,
      toArray_append,
      rows_append _ _ _ _ _ _ _ size]
    change List.zipWith _ _ (subtree P S header (first + n * 2^h) h) = _
    rw [subtree_eq, Nat.add_zero]

private theorem rows_join (header : Packed) (first h z top : Nat) (a : Array Node) :
    let low := rows header first h z a
    low.dropLast ++ rows header first top (h+z) (low.getLastD #[]) =
      rows header first (h+top) z a := by
  induction h generalizing z a with
  | zero => simp [rows]
  | succ h ih =>
    dsimp only
    have nonempty (b : Array Node) : rows header first h (z+1) b ≠ [] := by
      cases h <;> simp [rows]
    have last (b : Array Node) :
        (a :: rows header first h (z+1) b).getLastD #[] =
          (rows header first h (z+1) b).getLastD #[] := by
      cases h <;> rw [rows, List.getLastD_cons, List.getLastD_cons, List.getLastD_cons]
    rw [rows.eq_2 header first z a h, List.dropLast_cons_of_ne_nil (nonempty _), last,
      List.cons_append, show h+1+z = h+(z+1) by omega, ih,
      show h+1+top = h+top+1 by omega, rows.eq_2 header first z a (h+top)]

theorem parallelWith_eq {α : Type} (P S : Bytes) (first h : Nat) (work : Unit → α) :
    parallelWith P S first h work = (work (), parallel P S first h) := by
  rfl

theorem parallel_eq (P S : Bytes) (first h : Nat) :
    parallel P S first h = merkleNodes (singleInit (treePrefix P).toArray) first (h+5)
      (LeafBatch.generate P S first (2^(h+5))).toArray := by
  simp only [parallel, parallelWith]
  have join := rows_join (singleInit (treePrefix P).toArray) first h 0 5
    (LeafBatch.generate P S first (32 * 2^h)).toArray
  simp only [Nat.add_zero] at join
  rw [collect_eq, join, rows_eq, Nat.pow_add, Nat.mul_comm (2^h)]
  <;> rfl

end leanXMSS.Fast.BlockTree
