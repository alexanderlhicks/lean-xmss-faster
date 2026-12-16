module

public import HashSigTools.Fast.LeafInput
public import HashSigTools.Proof.SingleBlock
public import HashSigTools.Proof.Chain18

@[expose] public section

namespace FastKeccak.Leaf8

def indexBytes (i : Nat) : List UInt8 :=
  [(i >>> 24).toUInt8, (i >>> 16).toUInt8, (i >>> 8).toUInt8, i.toUInt8]

private theorem lane (a b c d : UInt8) (i : Nat) :
    (0 ^^^ (popWord (a :: b :: c :: d :: indexBytes 0)).1) ||| Chain18.counterLane i =
      (0 ^^^ (popWord (a :: b :: c :: d :: indexBytes i)).1) := by
  simp [popWord, indexBytes, Chain18.counterLane_eq, UInt64.or_assoc]

private theorem rawLane (a b c d : UInt8) (i : Nat) :
    (popWord (a :: b :: c :: d :: indexBytes 0)).1 ||| Chain18.counterLane i =
      (popWord (a :: b :: c :: d :: indexBytes i)).1 := by
  simpa using lane a b c d i

set_option maxRecDepth 8192 in
theorem withLeaf_shakeBlock (p s : List UInt8) (hp : p.length = 28) (i : Nat) :
    withLeaf (shakeBlock (p ++ (indexBytes 0 ++ s))) i =
      shakeBlock (p ++ (indexBytes i ++ s)) := by
  iterate 28
    obtain ⟨x, p, rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] from by
      intro h; rw [h] at hp; contradiction)
    simp only [List.length_cons, Nat.succ.injEq] at hp
  cases p <;> try contradiction
  unfold withLeaf shakeBlock xorRate
  congr 1
  exact lane _ _ _ _ i

set_option maxRecDepth 8192 in
/-- Inserting an index into an unpadded header leaves every other byte
unchanged. The suffix includes any remaining address words. -/
theorem withLeaf_popRate (p s : List UInt8) (hp : p.length = 28) (i : Nat) :
    withLeaf (popRate (p ++ (indexBytes 0 ++ s))).1 i =
      (popRate (p ++ (indexBytes i ++ s))).1 := by
  iterate 28
    obtain ⟨x, p, rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] from by
      intro h; rw [h] at hp; contradiction)
    simp only [List.length_cons, Nat.succ.injEq] at hp
  cases p <;> try contradiction
  unfold withLeaf popRate
  congr 1
  exact rawLane _ _ _ _ i

theorem withLeaf_readHeader (p s : List UInt8) (hp : p.length = 28) (i : Nat) :
    withLeaf (readHeader (p ++ (indexBytes 0 ++ s))) i =
      readHeader (p ++ (indexBytes i ++ s)) := by
  let firstFive := fun w : Packed ↦
    (⟨w.a00, w.a01, w.a02, w.a03, w.a04, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Packed)
  exact congrArg firstFive (withLeaf_popRate p s hp i)

theorem withLeaf_singleInit (p : List UInt8) (hp : p.length = 28) (i : Nat) :
    withLeaf (singleInit (p ++ indexBytes 0).toArray) i =
      singleInit (p ++ indexBytes i).toArray := by
  simpa only [List.append_nil, popRate_eq] using withLeaf_popRate p [] hp i

theorem mapBatches_eq (batch : Eight Nat → Eight Node18) (tail : List Nat → List Node18)
    (f : Nat → Node18) (hb : ∀ xs, batch xs = xs.map f)
    (ht : ∀ xs, tail xs = xs.map f) (xs : List Nat) :
    mapBatches batch tail xs = xs.map f := by
  induction xs using mapBatches.induct batch with
  | case1 a b c d e g h i rest ih => rw [mapBatches, hb, ih]; rfl
  | case2 rest h => rw [mapBatches.eq_2 _ _ _ h, ht]

end FastKeccak.Leaf8
