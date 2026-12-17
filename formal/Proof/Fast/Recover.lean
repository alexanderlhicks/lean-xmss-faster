module

public import Fast.Recover
public import Proof.Fast.Wots
public import Proof.Fast.Chains3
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
  rw [eight, Chains3.recover, Chains3.runEight_eq, Chain8.run_eq]
  rfl

private theorem fours_eq (header : Packed) (start : Nat) (xs : List Input) :
    fours header start xs = xs.map (single header start) := by
  induction xs using fours.induct header start with
  | case1 a b c d rest ih => rw [fours, four_eq, ih]; rfl
  | case2 | case3 => rw [fours, four_eq]; rfl
  | case4 | case5 => rfl

private theorem batches_eq (header : Packed) (start : Nat) (xs : List Input) :
    batches header start xs = xs.map (single header start) := by
  induction xs using batches.induct header start with
  | case1 a b c d e f g h rest ih => rw [batches, eight_eq, ih]; rfl
  | case2 | case3 | case4 => rw [batches, eight_eq]; rfl
  | case5 rest h8 h7 h6 h5 => rw [batches.eq_5 _ _ _ h8 h7 h6 h5, fours_eq]

theorem run_eq (header : Packed) (start : Nat) (xs : List Input) :
    run header start xs = xs.map (single header start) := by
  unfold run
  split
  · exact batches_eq _ _ _
  · exact fours_eq _ _ _

private theorem restore_eq (header : Packed) (ds : List Nat) (i : Nat) (vs : List Node) :
    let g := collect i (ds.drop i) vs
    restore (ds.drop i) vs ⟨g.zero.map (single header 0), g.one.map (single header 1),
      g.two.map (single header 2)⟩ =
      (vs.zipIdx i).map fun x ↦ single header (ds.getD x.2 0) x := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    have hd : (ds.drop i).headD 0 = ds.getD i 0 := by
      simp only [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    dsimp only [restore] at ih ⊢
    rw [List.zipIdx_cons, List.map_cons]
    match h : ds.getD i 0 with
    | 0 | 1 | 2 => simp only [collect, restoreWith, List.tail_drop, List.map_cons, hd, h, ih]
    | n + 3 =>
      have done : single header (n + 3) (v, i) = v := by
        simp [single, chainNodesWith, show 3 - (n + 3) = 0 by omega]
      simp only [collect, restoreWith, List.tail_drop, hd, h, done, ih]

theorem endpoints_eq (header : Packed) (ds : List Nat) (values : List Node) :
    endpoints header ds values = recoverNodes header ds values := by
  simp only [endpoints, run_eq, recoverNodes_eq]
  have h := restore_eq header ds 0 values
  rw [List.drop_zero] at h
  exact h

end leanXMSS.Fast.Recover
