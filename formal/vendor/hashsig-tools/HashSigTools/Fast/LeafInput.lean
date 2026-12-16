module

public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace FastKeccak.Leaf8

/-- The four-byte WOTS key-pair index starts at byte 28 of a seed and
address. All other bytes of the SHAKE input are constant within a tree. -/
def withLeaf (zero : Packed) (leaf : Nat) : Packed :=
  { zero with a03 := zero.a03 ||| Chain18.counterLane leaf }

end FastKeccak.Leaf8
