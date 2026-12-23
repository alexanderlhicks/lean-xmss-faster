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

theorem ext_get {α : Type} {x y : Eight α} (h : ∀ k < 8, x.get k = y.get k) : x = y := by
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨a4, a5, a6, a7⟩⟩ := x
  obtain ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩⟩ := y
  have e0 := h 0 (by omega); have e1 := h 1 (by omega); have e2 := h 2 (by omega)
  have e3 := h 3 (by omega); have e4 := h 4 (by omega); have e5 := h 5 (by omega)
  have e6 := h 6 (by omega); have e7 := h 7 (by omega)
  simp only [Eight.get] at e0 e1 e2 e3 e4 e5 e6 e7
  subst e0 e1 e2 e3 e4 e5 e6 e7
  rfl

theorem get_map {α β : Type} (f : α → β) (x : Eight α) (k : Nat) :
    (x.map f).get k = f (x.get k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

theorem get_ofFn {α : Type} (f : Nat → α) (k : Nat) (hk : k < 8) :
    (Eight.ofFn f).get k = f k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem lane_interleave (y : Eight Packed) (k : Nat) (hk : k < 8) :
    Eight.lane (Eight.interleave y) k = y.get k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

end FastKeccak.Eight
