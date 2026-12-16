module

public import HashSigTools.Fast.Keccak

@[expose] public section

namespace FastKeccak

/-- Four independent computations, in input order. -/
structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

@[inline] def Four.map {α β : Type} (f : α → β) (x : Four α) : Four β :=
  ⟨f x.a, f x.b, f x.c, f x.d⟩

@[inline] def Four.zipWith {α β γ : Type} (f : α → β → γ) (x : Four α) (y : Four β) : Four γ :=
  ⟨f x.a y.a, f x.b y.b, f x.c y.c, f x.d y.d⟩

/-- Adjacent fields hold the same Keccak lane from four independent messages.
Keeping the 100 words in one flat constructor lets LLVM vectorize the four calls
to the existing round and reuse the storage between rounds. -/
structure Wide where
  a00_0 : UInt64
  a00_1 : UInt64
  a00_2 : UInt64
  a00_3 : UInt64
  a01_0 : UInt64
  a01_1 : UInt64
  a01_2 : UInt64
  a01_3 : UInt64
  a02_0 : UInt64
  a02_1 : UInt64
  a02_2 : UInt64
  a02_3 : UInt64
  a03_0 : UInt64
  a03_1 : UInt64
  a03_2 : UInt64
  a03_3 : UInt64
  a04_0 : UInt64
  a04_1 : UInt64
  a04_2 : UInt64
  a04_3 : UInt64
  a05_0 : UInt64
  a05_1 : UInt64
  a05_2 : UInt64
  a05_3 : UInt64
  a06_0 : UInt64
  a06_1 : UInt64
  a06_2 : UInt64
  a06_3 : UInt64
  a07_0 : UInt64
  a07_1 : UInt64
  a07_2 : UInt64
  a07_3 : UInt64
  a08_0 : UInt64
  a08_1 : UInt64
  a08_2 : UInt64
  a08_3 : UInt64
  a09_0 : UInt64
  a09_1 : UInt64
  a09_2 : UInt64
  a09_3 : UInt64
  a10_0 : UInt64
  a10_1 : UInt64
  a10_2 : UInt64
  a10_3 : UInt64
  a11_0 : UInt64
  a11_1 : UInt64
  a11_2 : UInt64
  a11_3 : UInt64
  a12_0 : UInt64
  a12_1 : UInt64
  a12_2 : UInt64
  a12_3 : UInt64
  a13_0 : UInt64
  a13_1 : UInt64
  a13_2 : UInt64
  a13_3 : UInt64
  a14_0 : UInt64
  a14_1 : UInt64
  a14_2 : UInt64
  a14_3 : UInt64
  a15_0 : UInt64
  a15_1 : UInt64
  a15_2 : UInt64
  a15_3 : UInt64
  a16_0 : UInt64
  a16_1 : UInt64
  a16_2 : UInt64
  a16_3 : UInt64
  a17_0 : UInt64
  a17_1 : UInt64
  a17_2 : UInt64
  a17_3 : UInt64
  a18_0 : UInt64
  a18_1 : UInt64
  a18_2 : UInt64
  a18_3 : UInt64
  a19_0 : UInt64
  a19_1 : UInt64
  a19_2 : UInt64
  a19_3 : UInt64
  a20_0 : UInt64
  a20_1 : UInt64
  a20_2 : UInt64
  a20_3 : UInt64
  a21_0 : UInt64
  a21_1 : UInt64
  a21_2 : UInt64
  a21_3 : UInt64
  a22_0 : UInt64
  a22_1 : UInt64
  a22_2 : UInt64
  a22_3 : UInt64
  a23_0 : UInt64
  a23_1 : UInt64
  a23_2 : UInt64
  a23_3 : UInt64
  a24_0 : UInt64
  a24_1 : UInt64
  a24_2 : UInt64
  a24_3 : UInt64

@[inline] def interleave (p0 p1 p2 p3 : Packed) : Wide :=
  ⟨p0.a00, p1.a00, p2.a00, p3.a00,
    p0.a01, p1.a01, p2.a01, p3.a01,
    p0.a02, p1.a02, p2.a02, p3.a02,
    p0.a03, p1.a03, p2.a03, p3.a03,
    p0.a04, p1.a04, p2.a04, p3.a04,
    p0.a05, p1.a05, p2.a05, p3.a05,
    p0.a06, p1.a06, p2.a06, p3.a06,
    p0.a07, p1.a07, p2.a07, p3.a07,
    p0.a08, p1.a08, p2.a08, p3.a08,
    p0.a09, p1.a09, p2.a09, p3.a09,
    p0.a10, p1.a10, p2.a10, p3.a10,
    p0.a11, p1.a11, p2.a11, p3.a11,
    p0.a12, p1.a12, p2.a12, p3.a12,
    p0.a13, p1.a13, p2.a13, p3.a13,
    p0.a14, p1.a14, p2.a14, p3.a14,
    p0.a15, p1.a15, p2.a15, p3.a15,
    p0.a16, p1.a16, p2.a16, p3.a16,
    p0.a17, p1.a17, p2.a17, p3.a17,
    p0.a18, p1.a18, p2.a18, p3.a18,
    p0.a19, p1.a19, p2.a19, p3.a19,
    p0.a20, p1.a20, p2.a20, p3.a20,
    p0.a21, p1.a21, p2.a21, p3.a21,
    p0.a22, p1.a22, p2.a22, p3.a22,
    p0.a23, p1.a23, p2.a23, p3.a23,
    p0.a24, p1.a24, p2.a24, p3.a24⟩

@[inline] def get0 (w : Wide) : Packed :=
  ⟨w.a00_0, w.a01_0, w.a02_0, w.a03_0, w.a04_0,
    w.a05_0, w.a06_0, w.a07_0, w.a08_0, w.a09_0,
    w.a10_0, w.a11_0, w.a12_0, w.a13_0, w.a14_0,
    w.a15_0, w.a16_0, w.a17_0, w.a18_0, w.a19_0,
    w.a20_0, w.a21_0, w.a22_0, w.a23_0, w.a24_0⟩

@[inline] def get1 (w : Wide) : Packed :=
  ⟨w.a00_1, w.a01_1, w.a02_1, w.a03_1, w.a04_1,
    w.a05_1, w.a06_1, w.a07_1, w.a08_1, w.a09_1,
    w.a10_1, w.a11_1, w.a12_1, w.a13_1, w.a14_1,
    w.a15_1, w.a16_1, w.a17_1, w.a18_1, w.a19_1,
    w.a20_1, w.a21_1, w.a22_1, w.a23_1, w.a24_1⟩

@[inline] def get2 (w : Wide) : Packed :=
  ⟨w.a00_2, w.a01_2, w.a02_2, w.a03_2, w.a04_2,
    w.a05_2, w.a06_2, w.a07_2, w.a08_2, w.a09_2,
    w.a10_2, w.a11_2, w.a12_2, w.a13_2, w.a14_2,
    w.a15_2, w.a16_2, w.a17_2, w.a18_2, w.a19_2,
    w.a20_2, w.a21_2, w.a22_2, w.a23_2, w.a24_2⟩

@[inline] def get3 (w : Wide) : Packed :=
  ⟨w.a00_3, w.a01_3, w.a02_3, w.a03_3, w.a04_3,
    w.a05_3, w.a06_3, w.a07_3, w.a08_3, w.a09_3,
    w.a10_3, w.a11_3, w.a12_3, w.a13_3, w.a14_3,
    w.a15_3, w.a16_3, w.a17_3, w.a18_3, w.a19_3,
    w.a20_3, w.a21_3, w.a22_3, w.a23_3, w.a24_3⟩

@[inline] def round4 (a : Wide) (rc : UInt64) : Wide :=
  interleave (round (get0 a) rc) (round (get1 a) rc) (round (get2 a) rc) (round (get3 a) rc)

@[noinline] def pairRounds (a : Wide) (r0 r1 : UInt64) : Wide :=
  round4 (round4 a r0) r1

/-- Group two pairs of rounds. Keeping each inlined body to two rounds
reduces spills on targets with fewer vector registers.
The fixed schedule avoids walking the boxed round constants at runtime. -/
@[noinline] def wideRounds (a : Wide) (r0 r1 r2 r3 : UInt64) : Wide :=
  pairRounds (pairRounds a r0 r1) r2 r3

/-- The state stays interleaved across all 24 rounds. -/
@[inline] def permuteWide (w : Wide) : Wide :=
  let w := wideRounds w 0x0000000000000001 0x0000000000008082 0x800000000000808A 0x8000000080008000
  let w := wideRounds w 0x000000000000808B 0x0000000080000001 0x8000000080008081 0x8000000000008009
  let w := wideRounds w 0x000000000000008A 0x0000000000000088 0x0000000080008009 0x000000008000000A
  let w := wideRounds w 0x000000008000808B 0x800000000000008B 0x8000000000008089 0x8000000000008003
  let w := wideRounds w 0x8000000000008002 0x8000000000000080 0x000000000000800A 0x800000008000000A
  wideRounds w 0x8000000080008081 0x8000000000008080 0x0000000080000001 0x8000000080008008

@[inline] def permute4 (x : Four Packed) : Four Packed :=
  let w := permuteWide (interleave x.a x.b x.c x.d)
  ⟨get0 w, get1 w, get2 w, get3 w⟩

/-- Process full batches in order. Never invent inputs to fill the final batch. -/
@[specialize] def mapInFours {α β : Type} (single : α → β) (batch : Four α → Four β) :
    List α → List β
  | a :: b :: c :: d :: rest =>
    let ys := batch ⟨a, b, c, d⟩
    ys.a :: ys.b :: ys.c :: ys.d :: mapInFours single batch rest
  | rest => rest.map single

end FastKeccak
