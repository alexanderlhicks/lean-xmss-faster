module

public import HashSigTools.Fast.Chain8

@[expose] public section

namespace FastKeccak.Leaf8

open HashSigTools Chain20

def shakeBlock (data : List UInt8) : Packed :=
  xorRate (pack (Vector.replicate 25 0)) (popRate (Keccak.padBlock Keccak.shakePadFirst data)).1

abbrev shortInputs (xs : Four (List UInt8)) : Prop :=
  xs.a.length < Keccak.rate ∧ xs.b.length < Keccak.rate ∧
    xs.c.length < Keccak.rate ∧ xs.d.length < Keccak.rate

/-- A nonempty stream of blocks indexed by the number after the first.
The SHAKE and compression schedules may have different lengths. -/
def Blocks : Nat → Type
  | 0 => Packed
  | n + 1 => Packed × Blocks n

def squeeze8 : (n : Nat) → Eight Packed → Eight (Blocks n)
  | 0, states => states
  | n + 1, states => Eight.zipWith Prod.mk states (squeeze8 n (Eight.permute8 states))

/-- Advance all eight sponges together, including the padded last block. -/
def absorb8 : (n : Nat) → Eight Packed → Eight (Blocks n) → Eight Packed
  | 0, states, bs => Eight.permute8 (Eight.zipWith xorRate states bs)
  | n + 1, states, bs =>
    let next := Eight.permute8 (Eight.zipWith xorRate states (bs.map Prod.fst))
    absorb8 n next (bs.map Prod.snd)

def compress8 {n : Nat} (bs : Eight (Blocks n)) : Eight Node20 :=
  let zero := pack (Vector.replicate 25 0)
  let zeros : Four Packed := ⟨zero, zero, zero, zero⟩
  (absorb8 n ⟨zeros, zeros⟩ bs).map digestNode

end FastKeccak.Leaf8
