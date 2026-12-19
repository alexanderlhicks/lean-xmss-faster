module

public import HashSigTools.Fast.Eight
public import HashSigTools.Proof.Four

@[expose] public section

namespace FastKeccak.Eight

theorem unpack_interleave (x : Eight Packed) : unpack (interleave x) = x := rfl

private theorem round8_interleave (x : Eight Packed) (rc : UInt64) :
    round8 (interleave x) rc = interleave (x.map fun a ↦ round a rc) := rfl

private theorem wideRounds_interleave (x : Eight Packed) (r0 r1 r2 r3 : UInt64) :
    wideRounds (interleave x) r0 r1 r2 r3 =
      interleave (x.map fun a ↦ fourRounds a r0 r1 r2 r3) := by
  simp only [wideRounds, pairRounds, round8_interleave, fourRounds, map, Four.map]

theorem permute8_eq (x : Eight Packed) : permute8 x = x.map permute := by
  simp only [permute8, permuteWide, firstEight, middleEight, lastEight, eightRounds,
    wideRounds_interleave, unpack_interleave, map, Four.map, permute, permuteWith]

theorem interleave_unpack (w : Wide) : interleave (unpack w) = w := rfl

theorem permuteWide_eq : permuteWide = lift permute := by
  funext w
  rw [← interleave_unpack w, lift, unpack_interleave, ← permute8_eq]
  rfl

end FastKeccak.Eight
