module

public import HashSigTools.Fast.Tree8
public import HashSigTools.Proof.Eight
public import HashSigTools.Proof.Four

@[expose] public section

namespace FastKeccak.Tree8

open Chain18

def read : Nat → Source → List Node18
  | 0, _ => []
  | n+1, src => prepend (next src).1 (read n (next src).2)

theorem read_leaves (generate : Nat → Batch) (f : Nat → Node18)
    (h : ∀ i, generate i = (indices i).map f) (n i : Nat) :
    read n (.leaves generate i) = (List.range' i (n * 8)).map f := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [read, Source.leaves, next, Nat.succ_mul, h, ih]
    rfl

def level (block : Block) (low : Array Node18) : Array Node18 :=
  ((List.range (low.size / 2)).map fun i ↦
    digestNode (permute (block i (low.getD (2*i) ⟨0, 0, 0⟩)
      (low.getD (2*i+1) ⟨0, 0, 0⟩)))).toArray

private def pairs (block : Block) : Nat → List Node18 → List Node18
  | i, a :: b :: xs => digestNode (permute (block i a b)) :: pairs block (i+1) xs
  | _, _ => []

attribute [local irreducible] digestNode permute in
private theorem pairs_eq (block : Block) (i : Nat) (xs : List Node18) :
    pairs block i xs = (List.range (xs.length / 2)).map fun j ↦
      digestNode (permute (block (i + j) (xs.getD (2*j) ⟨0, 0, 0⟩)
        (xs.getD (2*j+1) ⟨0, 0, 0⟩))) := by
  induction i, xs using pairs.induct with
  | case1 i a b xs ih =>
    rw [pairs, ih, List.length_cons, List.length_cons,
      show (xs.length + 1 + 1) / 2 = xs.length / 2 + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    apply congrArg (List.cons _)
    apply List.map_congr_left
    intro j _
    dsimp only [Function.comp_apply]
    rw [show i + 1 + j = i + j.succ by omega, show 2 * j.succ = 2 * j + 2 by omega]
    rfl
  | case2 xs i h =>
    match xs with
    | [] | [_] => simp [pairs]
    | _ :: _ :: _ => exact False.elim (h _ _ _ rfl)

private theorem pairs_zero (block : Block) (xs : List Node18) :
    (pairs block 0 xs).toArray = level block xs.toArray := by
  simp only [pairs_eq, level, List.size_toArray, Nat.zero_add, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD, List.getElem?_toArray]

theorem hash_eq (xs : Eight Packed) : hash xs = xs.map (fun x ↦ digestNode (permute x)) := by
  unfold hash
  split
  · rw [Eight.permute8_eq]; rfl
  · rw [permute4_eq, permute4_eq]; rfl

private theorem reduceRow_eq (keep : Bool) (block : Block) (n i j : Nat) (src : Source) :
    let low := read (n * 2) src
    let out := reduceRow keep block n i j src
    read n (.inr out.parents) = pairs block i low ∧
      out.kept = (if keep then low else []) ∧ out.sibling = low[j]? := by
  induction n generalizing i j src with
  | zero => simp [reduceRow, read, pairs]
  | succ n ih =>
    specialize ih (i+8) (j-16) (next (next src).2).2
    rw [Nat.succ_mul, read, read, reduceRow]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [read, next, hash_eq]
      dsimp only
      rw [ih.1]
      rfl
    · rw [ih.2.1]
      cases keep <;> rfl
    · match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | k + 16 =>
        rw [ite_eq_right (by omega)]
        exact ih.2.2

/-- Scalar model with an array per level, including default lookup behavior. -/
def model {α : Type} (keep : Bool) (block : Nat → Block) (pick : Nat → Nat)
    (save : List Node18 → Option Node18 → α → α) (finish : Array Node18 → α) :
    Nat → Nat → Array Node18 → α
  | 0, _, low => finish low
  | n+1, z, low =>
    save (if keep then low.toList else []) low[pick z]?
      (model keep block pick save finish n (z+1) (level (block (z+1)) low))

theorem build_eq {α : Type} (keep : Bool) (block : Nat → Block) (pick : Nat → Nat)
    (save : List Node18 → Option Node18 → α → α) (finish : Array Node18 → α)
    (n z : Nat) (src : Source) :
    build keep block pick save finish n z src =
      model keep block pick save finish n z (read (2^n) src).toArray := by
  induction n generalizing z src with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hp, hk, hs⟩ := reduceRow_eq keep (block (z+1)) (2^n) 0 (pick z) src
    rw [build, model, Nat.pow_succ, ih, hp, pairs_zero, hk, hs, List.getElem?_toArray,
      List.toList_toArray]

end FastKeccak.Tree8
