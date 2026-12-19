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

/-- `xorRate` on each of eight interleaved states. -/
@[inline] def xorRate8 (s b : Eight.Wide) : Eight.Wide :=
  { s with
    a00_0 := s.a00_0 ^^^ b.a00_0,
    a00_1 := s.a00_1 ^^^ b.a00_1,
    a00_2 := s.a00_2 ^^^ b.a00_2,
    a00_3 := s.a00_3 ^^^ b.a00_3,
    a00_4 := s.a00_4 ^^^ b.a00_4,
    a00_5 := s.a00_5 ^^^ b.a00_5,
    a00_6 := s.a00_6 ^^^ b.a00_6,
    a00_7 := s.a00_7 ^^^ b.a00_7,
    a01_0 := s.a01_0 ^^^ b.a01_0,
    a01_1 := s.a01_1 ^^^ b.a01_1,
    a01_2 := s.a01_2 ^^^ b.a01_2,
    a01_3 := s.a01_3 ^^^ b.a01_3,
    a01_4 := s.a01_4 ^^^ b.a01_4,
    a01_5 := s.a01_5 ^^^ b.a01_5,
    a01_6 := s.a01_6 ^^^ b.a01_6,
    a01_7 := s.a01_7 ^^^ b.a01_7,
    a02_0 := s.a02_0 ^^^ b.a02_0,
    a02_1 := s.a02_1 ^^^ b.a02_1,
    a02_2 := s.a02_2 ^^^ b.a02_2,
    a02_3 := s.a02_3 ^^^ b.a02_3,
    a02_4 := s.a02_4 ^^^ b.a02_4,
    a02_5 := s.a02_5 ^^^ b.a02_5,
    a02_6 := s.a02_6 ^^^ b.a02_6,
    a02_7 := s.a02_7 ^^^ b.a02_7,
    a03_0 := s.a03_0 ^^^ b.a03_0,
    a03_1 := s.a03_1 ^^^ b.a03_1,
    a03_2 := s.a03_2 ^^^ b.a03_2,
    a03_3 := s.a03_3 ^^^ b.a03_3,
    a03_4 := s.a03_4 ^^^ b.a03_4,
    a03_5 := s.a03_5 ^^^ b.a03_5,
    a03_6 := s.a03_6 ^^^ b.a03_6,
    a03_7 := s.a03_7 ^^^ b.a03_7,
    a04_0 := s.a04_0 ^^^ b.a04_0,
    a04_1 := s.a04_1 ^^^ b.a04_1,
    a04_2 := s.a04_2 ^^^ b.a04_2,
    a04_3 := s.a04_3 ^^^ b.a04_3,
    a04_4 := s.a04_4 ^^^ b.a04_4,
    a04_5 := s.a04_5 ^^^ b.a04_5,
    a04_6 := s.a04_6 ^^^ b.a04_6,
    a04_7 := s.a04_7 ^^^ b.a04_7,
    a05_0 := s.a05_0 ^^^ b.a05_0,
    a05_1 := s.a05_1 ^^^ b.a05_1,
    a05_2 := s.a05_2 ^^^ b.a05_2,
    a05_3 := s.a05_3 ^^^ b.a05_3,
    a05_4 := s.a05_4 ^^^ b.a05_4,
    a05_5 := s.a05_5 ^^^ b.a05_5,
    a05_6 := s.a05_6 ^^^ b.a05_6,
    a05_7 := s.a05_7 ^^^ b.a05_7,
    a06_0 := s.a06_0 ^^^ b.a06_0,
    a06_1 := s.a06_1 ^^^ b.a06_1,
    a06_2 := s.a06_2 ^^^ b.a06_2,
    a06_3 := s.a06_3 ^^^ b.a06_3,
    a06_4 := s.a06_4 ^^^ b.a06_4,
    a06_5 := s.a06_5 ^^^ b.a06_5,
    a06_6 := s.a06_6 ^^^ b.a06_6,
    a06_7 := s.a06_7 ^^^ b.a06_7,
    a07_0 := s.a07_0 ^^^ b.a07_0,
    a07_1 := s.a07_1 ^^^ b.a07_1,
    a07_2 := s.a07_2 ^^^ b.a07_2,
    a07_3 := s.a07_3 ^^^ b.a07_3,
    a07_4 := s.a07_4 ^^^ b.a07_4,
    a07_5 := s.a07_5 ^^^ b.a07_5,
    a07_6 := s.a07_6 ^^^ b.a07_6,
    a07_7 := s.a07_7 ^^^ b.a07_7,
    a08_0 := s.a08_0 ^^^ b.a08_0,
    a08_1 := s.a08_1 ^^^ b.a08_1,
    a08_2 := s.a08_2 ^^^ b.a08_2,
    a08_3 := s.a08_3 ^^^ b.a08_3,
    a08_4 := s.a08_4 ^^^ b.a08_4,
    a08_5 := s.a08_5 ^^^ b.a08_5,
    a08_6 := s.a08_6 ^^^ b.a08_6,
    a08_7 := s.a08_7 ^^^ b.a08_7,
    a09_0 := s.a09_0 ^^^ b.a09_0,
    a09_1 := s.a09_1 ^^^ b.a09_1,
    a09_2 := s.a09_2 ^^^ b.a09_2,
    a09_3 := s.a09_3 ^^^ b.a09_3,
    a09_4 := s.a09_4 ^^^ b.a09_4,
    a09_5 := s.a09_5 ^^^ b.a09_5,
    a09_6 := s.a09_6 ^^^ b.a09_6,
    a09_7 := s.a09_7 ^^^ b.a09_7,
    a10_0 := s.a10_0 ^^^ b.a10_0,
    a10_1 := s.a10_1 ^^^ b.a10_1,
    a10_2 := s.a10_2 ^^^ b.a10_2,
    a10_3 := s.a10_3 ^^^ b.a10_3,
    a10_4 := s.a10_4 ^^^ b.a10_4,
    a10_5 := s.a10_5 ^^^ b.a10_5,
    a10_6 := s.a10_6 ^^^ b.a10_6,
    a10_7 := s.a10_7 ^^^ b.a10_7,
    a11_0 := s.a11_0 ^^^ b.a11_0,
    a11_1 := s.a11_1 ^^^ b.a11_1,
    a11_2 := s.a11_2 ^^^ b.a11_2,
    a11_3 := s.a11_3 ^^^ b.a11_3,
    a11_4 := s.a11_4 ^^^ b.a11_4,
    a11_5 := s.a11_5 ^^^ b.a11_5,
    a11_6 := s.a11_6 ^^^ b.a11_6,
    a11_7 := s.a11_7 ^^^ b.a11_7,
    a12_0 := s.a12_0 ^^^ b.a12_0,
    a12_1 := s.a12_1 ^^^ b.a12_1,
    a12_2 := s.a12_2 ^^^ b.a12_2,
    a12_3 := s.a12_3 ^^^ b.a12_3,
    a12_4 := s.a12_4 ^^^ b.a12_4,
    a12_5 := s.a12_5 ^^^ b.a12_5,
    a12_6 := s.a12_6 ^^^ b.a12_6,
    a12_7 := s.a12_7 ^^^ b.a12_7,
    a13_0 := s.a13_0 ^^^ b.a13_0,
    a13_1 := s.a13_1 ^^^ b.a13_1,
    a13_2 := s.a13_2 ^^^ b.a13_2,
    a13_3 := s.a13_3 ^^^ b.a13_3,
    a13_4 := s.a13_4 ^^^ b.a13_4,
    a13_5 := s.a13_5 ^^^ b.a13_5,
    a13_6 := s.a13_6 ^^^ b.a13_6,
    a13_7 := s.a13_7 ^^^ b.a13_7,
    a14_0 := s.a14_0 ^^^ b.a14_0,
    a14_1 := s.a14_1 ^^^ b.a14_1,
    a14_2 := s.a14_2 ^^^ b.a14_2,
    a14_3 := s.a14_3 ^^^ b.a14_3,
    a14_4 := s.a14_4 ^^^ b.a14_4,
    a14_5 := s.a14_5 ^^^ b.a14_5,
    a14_6 := s.a14_6 ^^^ b.a14_6,
    a14_7 := s.a14_7 ^^^ b.a14_7,
    tail := { s.tail with
      a15_0 := s.tail.a15_0 ^^^ b.tail.a15_0,
      a15_1 := s.tail.a15_1 ^^^ b.tail.a15_1,
      a15_2 := s.tail.a15_2 ^^^ b.tail.a15_2,
      a15_3 := s.tail.a15_3 ^^^ b.tail.a15_3,
      a15_4 := s.tail.a15_4 ^^^ b.tail.a15_4,
      a15_5 := s.tail.a15_5 ^^^ b.tail.a15_5,
      a15_6 := s.tail.a15_6 ^^^ b.tail.a15_6,
      a15_7 := s.tail.a15_7 ^^^ b.tail.a15_7,
      a16_0 := s.tail.a16_0 ^^^ b.tail.a16_0,
      a16_1 := s.tail.a16_1 ^^^ b.tail.a16_1,
      a16_2 := s.tail.a16_2 ^^^ b.tail.a16_2,
      a16_3 := s.tail.a16_3 ^^^ b.tail.a16_3,
      a16_4 := s.tail.a16_4 ^^^ b.tail.a16_4,
      a16_5 := s.tail.a16_5 ^^^ b.tail.a16_5,
      a16_6 := s.tail.a16_6 ^^^ b.tail.a16_6,
      a16_7 := s.tail.a16_7 ^^^ b.tail.a16_7 } }

/-- Eight zero states. -/
def zero8 : Eight.Wide :=
  let z := pack (Vector.replicate 25 0)
  Eight.interleave ⟨⟨z, z, z, z⟩, ⟨z, z, z, z⟩⟩

end FastKeccak.Leaf8
