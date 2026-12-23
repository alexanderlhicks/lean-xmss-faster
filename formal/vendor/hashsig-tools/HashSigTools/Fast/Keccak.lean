module

public import HashSigTools.Reference.Keccak

@[expose] public section

namespace FastKeccak
open HashSigTools
set_option autoImplicit false

/-- Lane `x + 5*y` is held in its own machine-word field. -/
structure Packed where
  a00 : UInt64
  a01 : UInt64
  a02 : UInt64
  a03 : UInt64
  a04 : UInt64
  a05 : UInt64
  a06 : UInt64
  a07 : UInt64
  a08 : UInt64
  a09 : UInt64
  a10 : UInt64
  a11 : UInt64
  a12 : UInt64
  a13 : UInt64
  a14 : UInt64
  a15 : UInt64
  a16 : UInt64
  a17 : UInt64
  a18 : UInt64
  a19 : UInt64
  a20 : UInt64
  a21 : UInt64
  a22 : UInt64
  a23 : UInt64
  a24 : UInt64

def pack (a : KeccakState) : Packed :=
  ⟨
    a[0], a[1], a[2], a[3], a[4],
    a[5], a[6], a[7], a[8], a[9],
    a[10], a[11], a[12], a[13], a[14],
    a[15], a[16], a[17], a[18], a[19],
    a[20], a[21], a[22], a[23], a[24]
  ⟩

def unpack (a : Packed) : KeccakState :=
  #v[
    a.a00, a.a01, a.a02, a.a03, a.a04,
    a.a05, a.a06, a.a07, a.a08, a.a09,
    a.a10, a.a11, a.a12, a.a13, a.a14,
    a.a15, a.a16, a.a17, a.a18, a.a19,
    a.a20, a.a21, a.a22, a.a23, a.a24
  ]

/-- One round, with literal lane positions and rotations. -/
@[inline] def round (a : Packed) (rc : UInt64) : Packed :=
  let ⟨
    a00, a01, a02, a03, a04,
    a05, a06, a07, a08, a09,
    a10, a11, a12, a13, a14,
    a15, a16, a17, a18, a19,
    a20, a21, a22, a23, a24
  ⟩ := a
  -- Theta column parities.
  let c0 := a00 ^^^ a05 ^^^ a10 ^^^ a15 ^^^ a20
  let c1 := a01 ^^^ a06 ^^^ a11 ^^^ a16 ^^^ a21
  let c2 := a02 ^^^ a07 ^^^ a12 ^^^ a17 ^^^ a22
  let c3 := a03 ^^^ a08 ^^^ a13 ^^^ a18 ^^^ a23
  let c4 := a04 ^^^ a09 ^^^ a14 ^^^ a19 ^^^ a24
  let r0 := (c0 <<< 1) ||| (c0 >>> 63)
  let r1 := (c1 <<< 1) ||| (c1 >>> 63)
  let r2 := (c2 <<< 1) ||| (c2 >>> 63)
  let r3 := (c3 <<< 1) ||| (c3 >>> 63)
  let r4 := (c4 <<< 1) ||| (c4 >>> 63)
  -- Theta, rho and pi, in the destination order.
  let t00 := a00 ^^^ c4 ^^^ r1
  let b00 := t00
  let t01 := a06 ^^^ c0 ^^^ r2
  let b01 := (t01 <<< 44) ||| (t01 >>> 20)
  let t02 := a12 ^^^ c1 ^^^ r3
  let b02 := (t02 <<< 43) ||| (t02 >>> 21)
  let t03 := a18 ^^^ c2 ^^^ r4
  let b03 := (t03 <<< 21) ||| (t03 >>> 43)
  let t04 := a24 ^^^ c3 ^^^ r0
  let b04 := (t04 <<< 14) ||| (t04 >>> 50)
  let t05 := a03 ^^^ c2 ^^^ r4
  let b05 := (t05 <<< 28) ||| (t05 >>> 36)
  let t06 := a09 ^^^ c3 ^^^ r0
  let b06 := (t06 <<< 20) ||| (t06 >>> 44)
  let t07 := a10 ^^^ c4 ^^^ r1
  let b07 := (t07 <<< 3) ||| (t07 >>> 61)
  let t08 := a16 ^^^ c0 ^^^ r2
  let b08 := (t08 <<< 45) ||| (t08 >>> 19)
  let t09 := a22 ^^^ c1 ^^^ r3
  let b09 := (t09 <<< 61) ||| (t09 >>> 3)
  let t10 := a01 ^^^ c0 ^^^ r2
  let b10 := (t10 <<< 1) ||| (t10 >>> 63)
  let t11 := a07 ^^^ c1 ^^^ r3
  let b11 := (t11 <<< 6) ||| (t11 >>> 58)
  let t12 := a13 ^^^ c2 ^^^ r4
  let b12 := (t12 <<< 25) ||| (t12 >>> 39)
  let t13 := a19 ^^^ c3 ^^^ r0
  let b13 := (t13 <<< 8) ||| (t13 >>> 56)
  let t14 := a20 ^^^ c4 ^^^ r1
  let b14 := (t14 <<< 18) ||| (t14 >>> 46)
  let t15 := a04 ^^^ c3 ^^^ r0
  let b15 := (t15 <<< 27) ||| (t15 >>> 37)
  let t16 := a05 ^^^ c4 ^^^ r1
  let b16 := (t16 <<< 36) ||| (t16 >>> 28)
  let t17 := a11 ^^^ c0 ^^^ r2
  let b17 := (t17 <<< 10) ||| (t17 >>> 54)
  let t18 := a17 ^^^ c1 ^^^ r3
  let b18 := (t18 <<< 15) ||| (t18 >>> 49)
  let t19 := a23 ^^^ c2 ^^^ r4
  let b19 := (t19 <<< 56) ||| (t19 >>> 8)
  let t20 := a02 ^^^ c1 ^^^ r3
  let b20 := (t20 <<< 62) ||| (t20 >>> 2)
  let t21 := a08 ^^^ c2 ^^^ r4
  let b21 := (t21 <<< 55) ||| (t21 >>> 9)
  let t22 := a14 ^^^ c3 ^^^ r0
  let b22 := (t22 <<< 39) ||| (t22 >>> 25)
  let t23 := a15 ^^^ c4 ^^^ r1
  let b23 := (t23 <<< 41) ||| (t23 >>> 23)
  let t24 := a21 ^^^ c0 ^^^ r2
  let b24 := (t24 <<< 2) ||| (t24 >>> 62)
  -- Chi on each row, and iota on lane zero.
  ⟨
    (b00 ^^^ (~~~b01 &&& b02)) ^^^ rc,
    b01 ^^^ (~~~b02 &&& b03),
    b02 ^^^ (~~~b03 &&& b04),
    b03 ^^^ (~~~b04 &&& b00),
    b04 ^^^ (~~~b00 &&& b01),
    b05 ^^^ (~~~b06 &&& b07),
    b06 ^^^ (~~~b07 &&& b08),
    b07 ^^^ (~~~b08 &&& b09),
    b08 ^^^ (~~~b09 &&& b05),
    b09 ^^^ (~~~b05 &&& b06),
    b10 ^^^ (~~~b11 &&& b12),
    b11 ^^^ (~~~b12 &&& b13),
    b12 ^^^ (~~~b13 &&& b14),
    b13 ^^^ (~~~b14 &&& b10),
    b14 ^^^ (~~~b10 &&& b11),
    b15 ^^^ (~~~b16 &&& b17),
    b16 ^^^ (~~~b17 &&& b18),
    b17 ^^^ (~~~b18 &&& b19),
    b18 ^^^ (~~~b19 &&& b15),
    b19 ^^^ (~~~b15 &&& b16),
    b20 ^^^ (~~~b21 &&& b22),
    b21 ^^^ (~~~b22 &&& b23),
    b22 ^^^ (~~~b23 &&& b24),
    b23 ^^^ (~~~b24 &&& b20),
    b24 ^^^ (~~~b20 &&& b21)
  ⟩

/-- Keep intermediate lanes local for four rounds, without replicating all 24
round bodies in the generated code. -/
@[noinline] def fourRounds (a : Packed) (r0 r1 r2 r3 : UInt64) : Packed :=
  round (round (round (round a r0) r1) r2) r3

/-- Keep the round constants shared between the full permutation and the
three-lane output used for 20-byte nodes. -/
@[inline] def permuteWith (finish : Packed → UInt64 → UInt64 → UInt64 → UInt64 → Packed)
    (a : Packed) : Packed :=
  let a := fourRounds a 0x0000000000000001 0x0000000000008082 0x800000000000808A 0x8000000080008000
  let a := fourRounds a 0x000000000000808B 0x0000000080000001 0x8000000080008081 0x8000000000008009
  let a := fourRounds a 0x000000000000008A 0x0000000000000088 0x0000000080008009 0x000000008000000A
  let a := fourRounds a 0x000000008000808B 0x800000000000008B 0x8000000000008089 0x8000000000008003
  let a := fourRounds a 0x8000000000008002 0x8000000000000080 0x000000000000800A 0x800000008000000A
  finish a 0x8000000080008081 0x8000000000008080 0x0000000080000001 0x8000000080008008

def permute (a : Packed) : Packed := permuteWith fourRounds a

/-- Only the first three lanes are meaningful. Clear the rest so a caller
can reuse the packed storage without retaining intermediate words. -/
@[inline] def firstThree (a : Packed) : Packed :=
  ⟨a.a00, a.a01, a.a02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Terminal output only. Inlining the last four rounds under the projection
lets the compiler discard the unused final rotations and chi outputs.
Intermediate sponge states must still use `permute`. -/
def permuteThree (a : Packed) : Packed :=
  permuteWith (fun s r0 r1 r2 r3 ↦
    firstThree (round (round (round (round s r0) r1) r2) r3)) a

def keccakF1600 (a : KeccakState) : KeccakState :=
  unpack (permute (pack a))

end FastKeccak
