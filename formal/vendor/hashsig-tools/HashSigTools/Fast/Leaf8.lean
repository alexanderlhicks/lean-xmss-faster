module

public import HashSigTools.Fast.Chain8

@[expose] public section

namespace FastKeccak.Leaf8

open HashSigTools Chain18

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

/-- Four 18-byte nodes fill nine lanes. Use a continuation so that neither
half of an eight-node group needs a list of boxed UInt64 values. -/
@[inline] def withNine (ns : Four Node18)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Packed) :
    Packed :=
  let (a, b, c, d) := (ns.a, ns.b, ns.c, ns.d)
  k a.lo a.mid
    (a.hi.toUInt64 ||| (b.lo <<< 16))
    ((b.lo >>> 48) ||| (b.mid <<< 16))
    ((b.mid >>> 48) ||| (b.hi.toUInt64 <<< 16) ||| (c.lo <<< 32))
    ((c.lo >>> 32) ||| (c.mid <<< 32))
    ((c.mid >>> 32) ||| (c.hi.toUInt64 <<< 32) ||| (d.lo <<< 48))
    ((d.lo >>> 16) ||| (d.mid <<< 48))
    ((d.mid >>> 16) ||| (d.hi.toUInt64 <<< 48))

/-- The first 18 words hold eight serialized 18-byte nodes. -/
@[inline] def packEndpoints (ys : Eight Node18) : Packed :=
  withNine ys.lo fun a b c d e f g h i ↦
    withNine ys.hi fun j k l m n o p q r ↦
      ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, 0, 0, 0, 0, 0, 0, 0⟩

def endpoints8 (t : Nat → Packed) (steps start : Nat) (lo hi : Four Node18) : Packed :=
  packEndpoints (Chain8.batch8 t steps start ⟨lo, hi⟩)

/-- The first 32 starts occupy 72 lanes in five SHAKE blocks.
Each group of eight starts one lane later in the next block. -/
@[inline] def first32With (endpoints : Nat → Four Node18 → Four Node18 → Packed)
    (a b c d e : Packed) :
    Packed × Packed × Packed × Packed :=
  let x0 := endpoints 0
    (ShakeChains.unpackFour a.a00 a.a01 a.a02 a.a03 a.a04 a.a05 a.a06 a.a07 a.a08)
    (ShakeChains.unpackFour a.a09 a.a10 a.a11 a.a12 a.a13 a.a14 a.a15 a.a16 b.a00)
  let x1 := endpoints 8
    (ShakeChains.unpackFour b.a01 b.a02 b.a03 b.a04 b.a05 b.a06 b.a07 b.a08 b.a09)
    (ShakeChains.unpackFour b.a10 b.a11 b.a12 b.a13 b.a14 b.a15 b.a16 c.a00 c.a01)
  let x2 := endpoints 16
    (ShakeChains.unpackFour c.a02 c.a03 c.a04 c.a05 c.a06 c.a07 c.a08 c.a09 c.a10)
    (ShakeChains.unpackFour c.a11 c.a12 c.a13 c.a14 c.a15 c.a16 d.a00 d.a01 d.a02)
  let x3 := endpoints 24
    (ShakeChains.unpackFour d.a03 d.a04 d.a05 d.a06 d.a07 d.a08 d.a09 d.a10 d.a11)
    (ShakeChains.unpackFour d.a12 d.a13 d.a14 d.a15 d.a16 e.a00 e.a01 e.a02 e.a03)
  (x0, x1, x2, x3)

@[inline] def first32 (t : Nat → Packed) (steps : Nat) (a b c d e : Packed) :
    Packed × Packed × Packed × Packed :=
  first32With (endpoints8 t steps) a b c d e

/-- The first four compression blocks consume the five header lanes and
63 endpoint lanes. The next block begins at lane 9 of group d. -/
@[inline] def prependPacked {n : Nat} (header : Packed) (a b c d : Packed)
    (rest : Blocks n) : Blocks (n + 4) :=
  (⟨header.a00, header.a01, header.a02, header.a03, header.a04, a.a00, a.a01, a.a02, a.a03,
    a.a04, a.a05, a.a06, a.a07, a.a08, a.a09, a.a10, a.a11, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨a.a12, a.a13, a.a14, a.a15, a.a16, a.a17, b.a00, b.a01, b.a02,
    b.a03, b.a04, b.a05, b.a06, b.a07, b.a08, b.a09, b.a10, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨b.a11, b.a12, b.a13, b.a14, b.a15, b.a16, b.a17, c.a00, c.a01,
    c.a02, c.a03, c.a04, c.a05, c.a06, c.a07, c.a08, c.a09, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨c.a10, c.a11, c.a12, c.a13, c.a14, c.a15, c.a16, c.a17, d.a00,
    d.a01, d.a02, d.a03, d.a04, d.a05, d.a06, d.a07, d.a08, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   rest)

/-- Read exactly the five header lanes used by WOTS compression. -/
def readHeader (bytes : List UInt8) : Packed :=
  let (p0, r) := popWord bytes
  let (p1, r) := popWord r
  let (p2, r) := popWord r
  let (p3, r) := popWord r
  let (p4, _) := popWord r
  ⟨p0, p1, p2, p3, p4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def prependFour {n : Nat} (header : List UInt8) (a b c d : Packed)
    (rest : Blocks n) : Blocks (n + 4) :=
  prependPacked (n := n) (readHeader header) a b c d rest

/-- Advance all eight sponges together, including the padded last block. -/
def absorb8 : (n : Nat) → Eight Packed → Eight (Blocks n) → Eight Packed
  | 0, states, bs => Eight.permute8 (Eight.zipWith xorRate states bs)
  | n + 1, states, bs =>
    let next := Eight.permute8 (Eight.zipWith xorRate states (bs.map Prod.fst))
    absorb8 n next (bs.map Prod.snd)

def compress8 {n : Nat} (bs : Eight (Blocks n)) : Eight Node18 :=
  let zero := pack (Vector.replicate 25 0)
  let zeros : Four Packed := ⟨zero, zero, zero, zero⟩
  (absorb8 n ⟨zeros, zeros⟩ bs).map digestNode

end FastKeccak.Leaf8
