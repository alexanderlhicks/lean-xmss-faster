module

public import HashSigTools.Fast.Four
public import HashSigTools.Proof.Keccak

@[expose] public section

namespace FastKeccak

private theorem round4_interleave (a b c d : Packed) (rc : UInt64) :
    round4 (interleave a b c d) rc =
      interleave (round a rc) (round b rc) (round c rc) (round d rc) := rfl

private theorem fold4_interleave (rc : List UInt64) (a b c d : Packed) :
    rc.foldl round4 (interleave a b c d) =
      interleave (rc.foldl round a) (rc.foldl round b) (rc.foldl round c) (rc.foldl round d) := by
  induction rc generalizing a b c d with
  | nil => rfl
  | cons r rs ih => simp only [List.foldl_cons, round4_interleave, ih]

theorem permute4_eq (x : Four Packed) : permute4 x = x.map permute := by
  unfold permute4 Four.map
  simp only [fold4_interleave, permute_eq_fold]
  rfl

theorem mapInFours_eq {α β : Type} (single : α → β) (batch : Four α → Four β)
    (h : ∀ x, batch x = x.map single) (xs : List α) :
    mapInFours single batch xs = xs.map single := by
  induction xs using mapInFours.induct batch with
  | case1 a b c d rest ih => rw [mapInFours, h, ih]; rfl
  | case2 rest h => rw [mapInFours] <;> exact h

end FastKeccak
