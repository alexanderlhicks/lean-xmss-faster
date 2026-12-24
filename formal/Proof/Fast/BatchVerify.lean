module

public import Fast.BatchVerify
public import Proof.Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem Verification.verify_eq (x : Verification) :
    x.verify = Ref.verify Keccak.keccakF1600 x.pk x.message x.signature.data.toList :=
  verifyBuffer_eq x.pk x.message x.signature

namespace Batch

private theorem get_zipWith {α β γ : Type} (f : α → β → γ) (x : Eight α) (y : Eight β) (k : Nat) :
    (x.zipWith f y).get k = f (x.get k) (y.get k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

private theorem path_length (x : Verification) (w : PendingPath) (h : prepare x = some w) :
    w.path.length = H := by
  unfold prepare prepareWith at h
  dsimp only [Signature.bufferBody] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst w
      dsimp only
      suffices ∀ n off, (Signature.fromBuffer x.signature n off).length = n by apply this
      intro n off
      induction n generalizing off with
      | zero => rfl
      | succ n ih => rw [Signature.fromBuffer, List.length_cons, ih]

/-- Every lane follows its own scalar path. Its sibling list has exactly
one node per remaining level, so the default of headD is unreachable. -/
theorem climb_eq (n z : Nat) (ws : Eight PendingPath) (vs : Eight Node) (i : Nat)
    (h : (ws.get i).path.length = n) :
    (climb n z ws vs).get i = climbFrom (ws.get i).header z (ws.get i).index
      (vs.get i) (ws.get i).path := by
  induction n generalizing z ws vs with
  | zero => rw [List.eq_nil_of_length_eq_zero h]; rfl
  | succ n ih =>
    rw [climb, ih _ _ _ (by rw [Eight.get_map]; simp [advance, h]),
      Eight.get_map, hashEight_eq, Eight.get_map, get_zipWith]
    cases hp : (ws.get i).path with
    | nil => simp [hp] at h
    | cons s ss =>
      simp only [advance, block, hp, List.tail_cons, List.headD_cons, climbFrom, parentHash]
      split <;> rfl

private theorem finish_eq (ws : Eight PendingPath) (h : ∀ i < 8, (ws.get i).path.length = H) :
    finish ws = ws.map PendingPath.finish := by
  apply Eight.ext_get
  intro i hi
  rw [finish, get_zipWith, climb_eq _ _ _ _ _ (h i hi), Eight.get_map, Eight.get_map]
  rfl

private theorem close_eq (xs : Eight Verification) :
    close (xs.map prepare) = xs.map Verification.verify := by
  have good (i : Nat) (w : PendingPath) (h : (xs.map prepare).get i = some w) :
      w.path.length = H := by
    rw [Eight.get_map] at h
    exact path_length _ _ h
  suffices ∀ ws : Eight (Option PendingPath),
      (∀ i w, ws.get i = some w → w.path.length = H) →
      close ws = ws.map (fun w ↦ w.elim false PendingPath.finish) by
    rw [this _ good]
    rfl
  intro ws hw
  rw [close.eq_def]
  split
  · rw [finish_eq]
    · rfl
    · intro i hi
      refine hw i _ ?_
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · rfl

theorem groups_eq (xs : List Verification) (acc : List Bool) :
    groups xs acc = acc.reverseAux (xs.map Verification.verify) := by
  induction xs, acc using groups.induct with
  | case1 a b c d e f g h rest acc xs ys ih =>
    rw [groups, ih]
    dsimp only [ys, xs]
    rw [close_eq]
    rfl
  | case2 rest acc h => rw [groups.eq_2 _ _ h]

end Batch

theorem verifyMany_eq (xs : List Verification) : verifyMany xs = xs.map Verification.verify := by
  unfold verifyMany
  split
  · rw [Batch.groups_eq]; rfl
  · rfl

end leanXMSS.Fast
