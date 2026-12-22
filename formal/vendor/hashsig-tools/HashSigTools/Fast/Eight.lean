module

public import HashSigTools.Fast.Four

@[expose] public section

namespace FastKeccak

/-- Two consecutive groups of four, in input order. -/
structure Eight (α : Type) where
  lo : Four α
  hi : Four α

namespace Eight

@[inline] def map {α β : Type} (f : α → β) (x : Eight α) : Eight β :=
  ⟨x.lo.map f, x.hi.map f⟩

/-- Element `k`, the last for `k ≥ 7`. -/
@[inline] def get {α : Type} (x : Eight α) : Nat → α
  | 0 => x.lo.a
  | 1 => x.lo.b
  | 2 => x.lo.c
  | 3 => x.lo.d
  | 4 => x.hi.a
  | 5 => x.hi.b
  | 6 => x.hi.c
  | _ => x.hi.d

/-- Eight values of a function of the index. -/
@[inline] def ofFn {α : Type} (f : Nat → α) : Eight α :=
  ⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩⟩

@[inline] def zipWith {α β γ : Type} (f : α → β → γ) (x : Eight α) (y : Eight β) : Eight γ :=
  ⟨x.lo.zipWith f y.lo, x.hi.zipWith f y.hi⟩

/-- The last ten lane rows. Lean limits the scalar fields in a constructor,
so the interleaved state uses two objects with complete rows in each. -/
structure Tail where
  a15_0 : UInt64
  a15_1 : UInt64
  a15_2 : UInt64
  a15_3 : UInt64
  a15_4 : UInt64
  a15_5 : UInt64
  a15_6 : UInt64
  a15_7 : UInt64
  a16_0 : UInt64
  a16_1 : UInt64
  a16_2 : UInt64
  a16_3 : UInt64
  a16_4 : UInt64
  a16_5 : UInt64
  a16_6 : UInt64
  a16_7 : UInt64
  a17_0 : UInt64
  a17_1 : UInt64
  a17_2 : UInt64
  a17_3 : UInt64
  a17_4 : UInt64
  a17_5 : UInt64
  a17_6 : UInt64
  a17_7 : UInt64
  a18_0 : UInt64
  a18_1 : UInt64
  a18_2 : UInt64
  a18_3 : UInt64
  a18_4 : UInt64
  a18_5 : UInt64
  a18_6 : UInt64
  a18_7 : UInt64
  a19_0 : UInt64
  a19_1 : UInt64
  a19_2 : UInt64
  a19_3 : UInt64
  a19_4 : UInt64
  a19_5 : UInt64
  a19_6 : UInt64
  a19_7 : UInt64
  a20_0 : UInt64
  a20_1 : UInt64
  a20_2 : UInt64
  a20_3 : UInt64
  a20_4 : UInt64
  a20_5 : UInt64
  a20_6 : UInt64
  a20_7 : UInt64
  a21_0 : UInt64
  a21_1 : UInt64
  a21_2 : UInt64
  a21_3 : UInt64
  a21_4 : UInt64
  a21_5 : UInt64
  a21_6 : UInt64
  a21_7 : UInt64
  a22_0 : UInt64
  a22_1 : UInt64
  a22_2 : UInt64
  a22_3 : UInt64
  a22_4 : UInt64
  a22_5 : UInt64
  a22_6 : UInt64
  a22_7 : UInt64
  a23_0 : UInt64
  a23_1 : UInt64
  a23_2 : UInt64
  a23_3 : UInt64
  a23_4 : UInt64
  a23_5 : UInt64
  a23_6 : UInt64
  a23_7 : UInt64
  a24_0 : UInt64
  a24_1 : UInt64
  a24_2 : UInt64
  a24_3 : UInt64
  a24_4 : UInt64
  a24_5 : UInt64
  a24_6 : UInt64
  a24_7 : UInt64

/-- Each row of eight consecutive words can occupy one 512-bit vector. -/
structure Wide where
  tail : Tail
  a00_0 : UInt64
  a00_1 : UInt64
  a00_2 : UInt64
  a00_3 : UInt64
  a00_4 : UInt64
  a00_5 : UInt64
  a00_6 : UInt64
  a00_7 : UInt64
  a01_0 : UInt64
  a01_1 : UInt64
  a01_2 : UInt64
  a01_3 : UInt64
  a01_4 : UInt64
  a01_5 : UInt64
  a01_6 : UInt64
  a01_7 : UInt64
  a02_0 : UInt64
  a02_1 : UInt64
  a02_2 : UInt64
  a02_3 : UInt64
  a02_4 : UInt64
  a02_5 : UInt64
  a02_6 : UInt64
  a02_7 : UInt64
  a03_0 : UInt64
  a03_1 : UInt64
  a03_2 : UInt64
  a03_3 : UInt64
  a03_4 : UInt64
  a03_5 : UInt64
  a03_6 : UInt64
  a03_7 : UInt64
  a04_0 : UInt64
  a04_1 : UInt64
  a04_2 : UInt64
  a04_3 : UInt64
  a04_4 : UInt64
  a04_5 : UInt64
  a04_6 : UInt64
  a04_7 : UInt64
  a05_0 : UInt64
  a05_1 : UInt64
  a05_2 : UInt64
  a05_3 : UInt64
  a05_4 : UInt64
  a05_5 : UInt64
  a05_6 : UInt64
  a05_7 : UInt64
  a06_0 : UInt64
  a06_1 : UInt64
  a06_2 : UInt64
  a06_3 : UInt64
  a06_4 : UInt64
  a06_5 : UInt64
  a06_6 : UInt64
  a06_7 : UInt64
  a07_0 : UInt64
  a07_1 : UInt64
  a07_2 : UInt64
  a07_3 : UInt64
  a07_4 : UInt64
  a07_5 : UInt64
  a07_6 : UInt64
  a07_7 : UInt64
  a08_0 : UInt64
  a08_1 : UInt64
  a08_2 : UInt64
  a08_3 : UInt64
  a08_4 : UInt64
  a08_5 : UInt64
  a08_6 : UInt64
  a08_7 : UInt64
  a09_0 : UInt64
  a09_1 : UInt64
  a09_2 : UInt64
  a09_3 : UInt64
  a09_4 : UInt64
  a09_5 : UInt64
  a09_6 : UInt64
  a09_7 : UInt64
  a10_0 : UInt64
  a10_1 : UInt64
  a10_2 : UInt64
  a10_3 : UInt64
  a10_4 : UInt64
  a10_5 : UInt64
  a10_6 : UInt64
  a10_7 : UInt64
  a11_0 : UInt64
  a11_1 : UInt64
  a11_2 : UInt64
  a11_3 : UInt64
  a11_4 : UInt64
  a11_5 : UInt64
  a11_6 : UInt64
  a11_7 : UInt64
  a12_0 : UInt64
  a12_1 : UInt64
  a12_2 : UInt64
  a12_3 : UInt64
  a12_4 : UInt64
  a12_5 : UInt64
  a12_6 : UInt64
  a12_7 : UInt64
  a13_0 : UInt64
  a13_1 : UInt64
  a13_2 : UInt64
  a13_3 : UInt64
  a13_4 : UInt64
  a13_5 : UInt64
  a13_6 : UInt64
  a13_7 : UInt64
  a14_0 : UInt64
  a14_1 : UInt64
  a14_2 : UInt64
  a14_3 : UInt64
  a14_4 : UInt64
  a14_5 : UInt64
  a14_6 : UInt64
  a14_7 : UInt64

@[inline] def interleave (x : Eight Packed) : Wide :=
  ⟨⟨x.lo.a.a15, x.lo.b.a15, x.lo.c.a15, x.lo.d.a15, x.hi.a.a15, x.hi.b.a15, x.hi.c.a15, x.hi.d.a15,
    x.lo.a.a16, x.lo.b.a16, x.lo.c.a16, x.lo.d.a16, x.hi.a.a16, x.hi.b.a16, x.hi.c.a16, x.hi.d.a16,
    x.lo.a.a17, x.lo.b.a17, x.lo.c.a17, x.lo.d.a17, x.hi.a.a17, x.hi.b.a17, x.hi.c.a17, x.hi.d.a17,
    x.lo.a.a18, x.lo.b.a18, x.lo.c.a18, x.lo.d.a18, x.hi.a.a18, x.hi.b.a18, x.hi.c.a18, x.hi.d.a18,
    x.lo.a.a19, x.lo.b.a19, x.lo.c.a19, x.lo.d.a19, x.hi.a.a19, x.hi.b.a19, x.hi.c.a19, x.hi.d.a19,
    x.lo.a.a20, x.lo.b.a20, x.lo.c.a20, x.lo.d.a20, x.hi.a.a20, x.hi.b.a20, x.hi.c.a20, x.hi.d.a20,
    x.lo.a.a21, x.lo.b.a21, x.lo.c.a21, x.lo.d.a21, x.hi.a.a21, x.hi.b.a21, x.hi.c.a21, x.hi.d.a21,
    x.lo.a.a22, x.lo.b.a22, x.lo.c.a22, x.lo.d.a22, x.hi.a.a22, x.hi.b.a22, x.hi.c.a22, x.hi.d.a22,
    x.lo.a.a23, x.lo.b.a23, x.lo.c.a23, x.lo.d.a23, x.hi.a.a23, x.hi.b.a23, x.hi.c.a23, x.hi.d.a23,
    x.lo.a.a24, x.lo.b.a24, x.lo.c.a24, x.lo.d.a24, x.hi.a.a24, x.hi.b.a24, x.hi.c.a24, x.hi.d.a24⟩,
    x.lo.a.a00, x.lo.b.a00, x.lo.c.a00, x.lo.d.a00, x.hi.a.a00, x.hi.b.a00, x.hi.c.a00, x.hi.d.a00,
    x.lo.a.a01, x.lo.b.a01, x.lo.c.a01, x.lo.d.a01, x.hi.a.a01, x.hi.b.a01, x.hi.c.a01, x.hi.d.a01,
    x.lo.a.a02, x.lo.b.a02, x.lo.c.a02, x.lo.d.a02, x.hi.a.a02, x.hi.b.a02, x.hi.c.a02, x.hi.d.a02,
    x.lo.a.a03, x.lo.b.a03, x.lo.c.a03, x.lo.d.a03, x.hi.a.a03, x.hi.b.a03, x.hi.c.a03, x.hi.d.a03,
    x.lo.a.a04, x.lo.b.a04, x.lo.c.a04, x.lo.d.a04, x.hi.a.a04, x.hi.b.a04, x.hi.c.a04, x.hi.d.a04,
    x.lo.a.a05, x.lo.b.a05, x.lo.c.a05, x.lo.d.a05, x.hi.a.a05, x.hi.b.a05, x.hi.c.a05, x.hi.d.a05,
    x.lo.a.a06, x.lo.b.a06, x.lo.c.a06, x.lo.d.a06, x.hi.a.a06, x.hi.b.a06, x.hi.c.a06, x.hi.d.a06,
    x.lo.a.a07, x.lo.b.a07, x.lo.c.a07, x.lo.d.a07, x.hi.a.a07, x.hi.b.a07, x.hi.c.a07, x.hi.d.a07,
    x.lo.a.a08, x.lo.b.a08, x.lo.c.a08, x.lo.d.a08, x.hi.a.a08, x.hi.b.a08, x.hi.c.a08, x.hi.d.a08,
    x.lo.a.a09, x.lo.b.a09, x.lo.c.a09, x.lo.d.a09, x.hi.a.a09, x.hi.b.a09, x.hi.c.a09, x.hi.d.a09,
    x.lo.a.a10, x.lo.b.a10, x.lo.c.a10, x.lo.d.a10, x.hi.a.a10, x.hi.b.a10, x.hi.c.a10, x.hi.d.a10,
    x.lo.a.a11, x.lo.b.a11, x.lo.c.a11, x.lo.d.a11, x.hi.a.a11, x.hi.b.a11, x.hi.c.a11, x.hi.d.a11,
    x.lo.a.a12, x.lo.b.a12, x.lo.c.a12, x.lo.d.a12, x.hi.a.a12, x.hi.b.a12, x.hi.c.a12, x.hi.d.a12,
    x.lo.a.a13, x.lo.b.a13, x.lo.c.a13, x.lo.d.a13, x.hi.a.a13, x.hi.b.a13, x.hi.c.a13, x.hi.d.a13,
    x.lo.a.a14, x.lo.b.a14, x.lo.c.a14, x.lo.d.a14, x.hi.a.a14, x.hi.b.a14, x.hi.c.a14, x.hi.d.a14⟩

@[inline] def get0 (w : Wide) : Packed :=
  ⟨w.a00_0, w.a01_0, w.a02_0, w.a03_0, w.a04_0,
    w.a05_0, w.a06_0, w.a07_0, w.a08_0, w.a09_0,
    w.a10_0, w.a11_0, w.a12_0, w.a13_0, w.a14_0,
    w.tail.a15_0, w.tail.a16_0, w.tail.a17_0, w.tail.a18_0, w.tail.a19_0,
    w.tail.a20_0, w.tail.a21_0, w.tail.a22_0, w.tail.a23_0, w.tail.a24_0⟩

@[inline] def get1 (w : Wide) : Packed :=
  ⟨w.a00_1, w.a01_1, w.a02_1, w.a03_1, w.a04_1,
    w.a05_1, w.a06_1, w.a07_1, w.a08_1, w.a09_1,
    w.a10_1, w.a11_1, w.a12_1, w.a13_1, w.a14_1,
    w.tail.a15_1, w.tail.a16_1, w.tail.a17_1, w.tail.a18_1, w.tail.a19_1,
    w.tail.a20_1, w.tail.a21_1, w.tail.a22_1, w.tail.a23_1, w.tail.a24_1⟩

@[inline] def get2 (w : Wide) : Packed :=
  ⟨w.a00_2, w.a01_2, w.a02_2, w.a03_2, w.a04_2,
    w.a05_2, w.a06_2, w.a07_2, w.a08_2, w.a09_2,
    w.a10_2, w.a11_2, w.a12_2, w.a13_2, w.a14_2,
    w.tail.a15_2, w.tail.a16_2, w.tail.a17_2, w.tail.a18_2, w.tail.a19_2,
    w.tail.a20_2, w.tail.a21_2, w.tail.a22_2, w.tail.a23_2, w.tail.a24_2⟩

@[inline] def get3 (w : Wide) : Packed :=
  ⟨w.a00_3, w.a01_3, w.a02_3, w.a03_3, w.a04_3,
    w.a05_3, w.a06_3, w.a07_3, w.a08_3, w.a09_3,
    w.a10_3, w.a11_3, w.a12_3, w.a13_3, w.a14_3,
    w.tail.a15_3, w.tail.a16_3, w.tail.a17_3, w.tail.a18_3, w.tail.a19_3,
    w.tail.a20_3, w.tail.a21_3, w.tail.a22_3, w.tail.a23_3, w.tail.a24_3⟩

@[inline] def get4 (w : Wide) : Packed :=
  ⟨w.a00_4, w.a01_4, w.a02_4, w.a03_4, w.a04_4,
    w.a05_4, w.a06_4, w.a07_4, w.a08_4, w.a09_4,
    w.a10_4, w.a11_4, w.a12_4, w.a13_4, w.a14_4,
    w.tail.a15_4, w.tail.a16_4, w.tail.a17_4, w.tail.a18_4, w.tail.a19_4,
    w.tail.a20_4, w.tail.a21_4, w.tail.a22_4, w.tail.a23_4, w.tail.a24_4⟩

@[inline] def get5 (w : Wide) : Packed :=
  ⟨w.a00_5, w.a01_5, w.a02_5, w.a03_5, w.a04_5,
    w.a05_5, w.a06_5, w.a07_5, w.a08_5, w.a09_5,
    w.a10_5, w.a11_5, w.a12_5, w.a13_5, w.a14_5,
    w.tail.a15_5, w.tail.a16_5, w.tail.a17_5, w.tail.a18_5, w.tail.a19_5,
    w.tail.a20_5, w.tail.a21_5, w.tail.a22_5, w.tail.a23_5, w.tail.a24_5⟩

@[inline] def get6 (w : Wide) : Packed :=
  ⟨w.a00_6, w.a01_6, w.a02_6, w.a03_6, w.a04_6,
    w.a05_6, w.a06_6, w.a07_6, w.a08_6, w.a09_6,
    w.a10_6, w.a11_6, w.a12_6, w.a13_6, w.a14_6,
    w.tail.a15_6, w.tail.a16_6, w.tail.a17_6, w.tail.a18_6, w.tail.a19_6,
    w.tail.a20_6, w.tail.a21_6, w.tail.a22_6, w.tail.a23_6, w.tail.a24_6⟩

@[inline] def get7 (w : Wide) : Packed :=
  ⟨w.a00_7, w.a01_7, w.a02_7, w.a03_7, w.a04_7,
    w.a05_7, w.a06_7, w.a07_7, w.a08_7, w.a09_7,
    w.a10_7, w.a11_7, w.a12_7, w.a13_7, w.a14_7,
    w.tail.a15_7, w.tail.a16_7, w.tail.a17_7, w.tail.a18_7, w.tail.a19_7,
    w.tail.a20_7, w.tail.a21_7, w.tail.a22_7, w.tail.a23_7, w.tail.a24_7⟩

@[inline] def unpack (w : Wide) : Eight Packed :=
  ⟨⟨get0 w, get1 w, get2 w, get3 w⟩, ⟨get4 w, get5 w, get6 w, get7 w⟩⟩

/-- State `k` of eight interleaved states. -/
@[inline] def lane (w : Wide) : Nat → Packed
  | 0 => get0 w
  | 1 => get1 w
  | 2 => get2 w
  | 3 => get3 w
  | 4 => get4 w
  | 5 => get5 w
  | 6 => get6 w
  | _ => get7 w

/-- A scalar function applied to each of the eight states. -/
@[inline] def lift (f : Packed → Packed) (w : Wide) : Wide :=
  interleave ((unpack w).map f)

@[inline] def round8 (w : Wide) (rc : UInt64) : Wide :=
  interleave ⟨⟨round (get0 w) rc, round (get1 w) rc, round (get2 w) rc, round (get3 w) rc⟩,
    ⟨round (get4 w) rc, round (get5 w) rc, round (get6 w) rc, round (get7 w) rc⟩⟩

/-- The portable build keeps the round body small. On AVX-512 the native
builder raises Lean's inlining threshold for this module so these pairs
and groups of four can fuse into a single eight-round body. -/
def pairRounds (a : Wide) (r0 r1 : UInt64) : Wide :=
  round8 (round8 a r0) r1

def wideRounds (a : Wide) (r0 r1 r2 r3 : UInt64) : Wide :=
  pairRounds (pairRounds a r0 r1) r2 r3

set_option maxRecDepth 32768 in
/-- Bound the size of the inlined round body even in the native build. -/
@[noinline] def eightRounds (a : Wide) (r0 r1 r2 r3 r4 r5 r6 r7 : UInt64) : Wide :=
  wideRounds (wideRounds a r0 r1 r2 r3) r4 r5 r6 r7

/-- Use the same round constants for a complete permutation and for
chain steps that inline the groups on either side of a digest. -/
abbrev RoundGroup := Wide → UInt64 → UInt64 → UInt64 → UInt64 →
  UInt64 → UInt64 → UInt64 → UInt64 → Wide

@[inline] def firstEight (run : RoundGroup) (w : Wide) : Wide :=
  run w
    0x0000000000000001 0x0000000000008082 0x800000000000808A 0x8000000080008000
    0x000000000000808B 0x0000000080000001 0x8000000080008081 0x8000000000008009

@[inline] def middleEight (w : Wide) : Wide :=
  eightRounds w
    0x000000000000008A 0x0000000000000088 0x0000000080008009 0x000000008000000A
    0x000000008000808B 0x800000000000008B 0x8000000000008089 0x8000000000008003

@[inline] def lastEight (run : RoundGroup) (w : Wide) : Wide :=
  run w
    0x8000000000008002 0x8000000000000080 0x000000000000800A 0x800000008000000A
    0x8000000080008081 0x8000000000008080 0x0000000080000001 0x8000000080008008

/-- The state stays interleaved across all 24 rounds. -/
@[inline] def permuteWide (w : Wide) : Wide :=
  lastEight eightRounds (middleEight (firstEight eightRounds w))

@[inline] def permute8 (x : Eight Packed) : Eight Packed :=
  unpack (permuteWide (interleave x))

end Eight
end FastKeccak
