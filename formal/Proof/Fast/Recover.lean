module

public import Fast.Recover
public import Proof.Fast.Wots
public import HashSigTools.Proof.Chain8

@[expose] public section

namespace leanXMSS.Fast.Recover

open FastKeccak

private theorem four_eq (header : Packed) (start : Nat) (xs : Four Input) :
    four header start xs = xs.map (single header start) := by
  unfold four
  rw [Chain18.run_eq]
  rfl

private theorem eight_eq (header : Packed) (start : Nat) (xs : Eight Input) :
    eight header start xs = xs.map (single header start) := by
  unfold eight
  rw [Chain8.run_eq]
  rfl

private theorem batches_eq (header : Packed) (start : Nat) (xs : List Input) :
    batches header start xs = xs.map (single header start) := by
  induction xs using batches.induct header start with
  | case1 a b c d e f g h rest ih => rw [batches, eight_eq, ih]; rfl
  | case2 rest h =>
    rw [batches.eq_2 _ _ _ h, mapInFours_eq _ _ (four_eq _ _)]

theorem run_eq (header : Packed) (start : Nat) (xs : List Input) :
    run header start xs = xs.map (single header start) := by
  unfold run
  split
  · exact batches_eq _ _ _
  · exact mapInFours_eq _ _ (four_eq _ _) _

private theorem restore_eq (header : Packed) (ds : Array Nat) (xs : List Input) :
    let g := collect ds xs
    restore ds xs ⟨g.zero.map (single header 0), g.one.map (single header 1),
      g.two.map (single header 2)⟩ =
      xs.map fun x ↦ single header (ds[x.2]?.getD 0) x := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only at ih ⊢
    match h : ds[x.2]?.getD 0 with
    | 0 | 1 | 2 => simp only [collect, restore, List.map_cons, h, ih]
    | n + 3 =>
      have done : single header (n + 3) x = x.1 := by
        simp [single, chainNodesWith, show 3 - (n + 3) = 0 by omega]
      simp only [collect, restore, List.map_cons, h, done, ih]

theorem endpoints_eq (header : Packed) (ds : List Nat) (values : List Node) :
    endpoints header ds values = recoverNodes header ds values := by
  simp only [endpoints, run_eq, restore_eq, recoverNodes_eq, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]
  rfl

end leanXMSS.Fast.Recover
