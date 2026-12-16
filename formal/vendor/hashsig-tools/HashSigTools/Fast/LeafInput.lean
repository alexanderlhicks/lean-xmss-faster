module

public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace FastKeccak.Leaf8

/-- The four-byte WOTS key-pair index starts at byte 28 of a seed and
address. All other bytes of the SHAKE input are constant within a tree. -/
def withLeaf (zero : Packed) (leaf : Nat) : Packed :=
  { zero with a03 := zero.a03 ||| Chain18.counterLane leaf }

/-- Each address type has a different domain byte. All three templates
carry a zero key-pair index until a batch selects its leaves. -/
structure Templates where
  prf : Packed
  chain : Packed
  pk : Packed

/-- Process the supplied indices, preserving chunk offsets and short tails. -/
def mapBatches (batch : Eight Nat → Eight Node18) (tail : List Nat → List Node18) :
    List Nat → List Node18
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := batch ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (mapBatches batch tail rest))
  | rest => tail rest

end FastKeccak.Leaf8
