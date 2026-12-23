module

public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace FastKeccak.Leaf8

/-- The four-byte big-endian key-pair index is bytes 30–33 of a 20-byte seed and an address: the
last two bytes of lane 3 and the first two of lane 4, as the chain step sits in lanes 4 and 5.
Every other byte of a leaf's SHAKE input and hash headers is constant within a tree. -/
def withLeaf (zero : Packed) (leaf : Nat) : Packed :=
  { zero with
    a03 := zero.a03 ||| Chain20.stepHigh leaf
    a04 := zero.a04 ||| Chain20.stepLow leaf }

/-- Process the supplied indices, preserving chunk offsets and short tails. -/
def mapBatches {β : Type} (batch : Eight Nat → Eight β) (tail : List Nat → List β) :
    List Nat → List β
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := batch ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (mapBatches batch tail rest))
  | rest => tail rest

end FastKeccak.Leaf8
