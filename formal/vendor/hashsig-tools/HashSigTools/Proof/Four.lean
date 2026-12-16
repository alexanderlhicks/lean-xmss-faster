module

public import HashSigTools.Fast.Four
public import HashSigTools.Proof.Keccak

@[expose] public section

namespace FastKeccak

private theorem round4_interleave (a b c d : Packed) (rc : UInt64) :
    round4 (interleave a b c d) rc =
      interleave (round a rc) (round b rc) (round c rc) (round d rc) := rfl

private theorem wideRounds_interleave (a b c d : Packed) (r0 r1 r2 r3 : UInt64) :
    wideRounds (interleave a b c d) r0 r1 r2 r3 =
      interleave (fourRounds a r0 r1 r2 r3) (fourRounds b r0 r1 r2 r3)
        (fourRounds c r0 r1 r2 r3) (fourRounds d r0 r1 r2 r3) := by
  simp only [wideRounds, pairRounds, round4_interleave, fourRounds]

theorem permute4_eq (x : Four Packed) : permute4 x = x.map permute := by
  simp only [permute4, permuteWide, Four.map, wideRounds_interleave, permute]
  rfl

theorem mapInFours_eq {α β : Type} (single : α → β) (batch : Four α → Four β)
    (h : ∀ x, batch x = x.map single) (xs : List α) :
    mapInFours single batch xs = xs.map single := by
  induction xs using mapInFours.induct batch with
  | case1 a b c d rest ih => rw [mapInFours, h, ih]; rfl
  | case2 rest h => rw [mapInFours] <;> exact h

end FastKeccak
