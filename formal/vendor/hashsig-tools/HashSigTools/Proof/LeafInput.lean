module

public import HashSigTools.Fast.LeafInput

@[expose] public section

namespace FastKeccak.Leaf8

def indexBytes (i : Nat) : List UInt8 :=
  [(i >>> 24).toUInt8, (i >>> 16).toUInt8, (i >>> 8).toUInt8, i.toUInt8]

private theorem lane (a b c d : UInt8) (i : Nat) :
    (0 ^^^ (popWord (a :: b :: c :: d :: indexBytes 0)).1) ||| Chain18.counterLane i =
      (0 ^^^ (popWord (a :: b :: c :: d :: indexBytes i)).1) := by
  simp [popWord, indexBytes, Chain18.counterLane, UInt64.or_assoc]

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

end FastKeccak.Leaf8
