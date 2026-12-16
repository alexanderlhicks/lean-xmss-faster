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

end leanXMSS.Fast.BlockTree
