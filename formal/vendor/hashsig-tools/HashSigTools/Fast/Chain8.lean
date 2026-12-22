module

meta import HashSigTools.Fast.ChainOptions
meta import Lean.Elab.Term.TermElabM
public import HashSigTools.Fast.Eight
public import HashSigTools.Fast.ShakeChains

@[expose] public section

namespace FastKeccak.Chain8

open Chain20

@[inline] def blocks (ts : Four Packed) (vs : Four Node20) (i : Nat) : Four Packed :=
  ⟨chainBlock ts.a i vs.a, chainBlock ts.b i vs.b,
   chainBlock ts.c i vs.c, chainBlock ts.d i vs.d⟩

@[inline] def nextState (templates : Eight.Wide) (vs : Eight Node20) (i : Nat) : Eight.Wide :=
  let ts := Eight.unpack templates
  Eight.permuteWide (Eight.interleave ⟨blocks ts.lo vs.lo i, blocks ts.hi vs.hi i⟩)

@[inline] def digests (w : Eight.Wide) : Eight Node20 :=
  ⟨⟨digestNode (Eight.get0 w), digestNode (Eight.get1 w),
    digestNode (Eight.get2 w), digestNode (Eight.get3 w)⟩,
   ⟨digestNode (Eight.get4 w), digestNode (Eight.get5 w),
    digestNode (Eight.get6 w), digestNode (Eight.get7 w)⟩⟩

/-- Keep templates interleaved as well as digest words. Only the step
counter and the three digest lanes vary between steps. -/
def continue8 (ts : Eight.Wide) : Eight.Wide → Nat → Nat → Eight Node20
  | w, _, 0 => digests w
  | w, i, n + 1 => continue8 ts (nextState ts (digests w) i) (i + 1) n

def run (ts : Eight Packed) (vs : Eight Node20) (start count : Nat) : Eight Node20 :=
  match count with
  | 0 => vs
  | n + 1 =>
    let ts := Eight.interleave ts
    continue8 ts (nextState ts vs start) (start + 1) n

/-- Eight 20-byte nodes, one per lane, stored word by word so that each word of all
eight nodes is one row. -/
structure Nodes8 where
  (lo0 lo1 lo2 lo3 lo4 lo5 lo6 lo7 mid0 mid1 mid2 mid3 mid4 mid5 mid6 mid7 hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 : UInt64)

@[inline] def Nodes8.unpack (x : Nodes8) : Eight Node20 :=
  ⟨⟨⟨x.lo0, x.mid0, x.hi0⟩, ⟨x.lo1, x.mid1, x.hi1⟩, ⟨x.lo2, x.mid2, x.hi2⟩, ⟨x.lo3, x.mid3, x.hi3⟩⟩,
   ⟨⟨x.lo4, x.mid4, x.hi4⟩, ⟨x.lo5, x.mid5, x.hi5⟩, ⟨x.lo6, x.mid6, x.hi6⟩, ⟨x.lo7, x.mid7, x.hi7⟩⟩⟩

@[inline] def Nodes8.ofEight (x : Eight Node20) : Nodes8 :=
  ⟨x.lo.a.lo, x.lo.b.lo, x.lo.c.lo, x.lo.d.lo, x.hi.a.lo, x.hi.b.lo, x.hi.c.lo, x.hi.d.lo, x.lo.a.mid, x.lo.b.mid, x.lo.c.mid, x.lo.d.mid, x.hi.a.mid, x.hi.b.mid, x.hi.c.mid, x.hi.d.mid, x.lo.a.hi, x.lo.b.hi, x.lo.c.hi, x.lo.d.hi, x.hi.a.hi, x.hi.b.hi, x.hi.c.hi, x.hi.d.hi⟩

/-- Node `k` of eight, the last for `k ≥ 7`. -/
@[inline] def Nodes8.get (x : Nodes8) : Nat → Node20
  | 0 => ⟨x.lo0, x.mid0, x.hi0⟩
  | 1 => ⟨x.lo1, x.mid1, x.hi1⟩
  | 2 => ⟨x.lo2, x.mid2, x.hi2⟩
  | 3 => ⟨x.lo3, x.mid3, x.hi3⟩
  | 4 => ⟨x.lo4, x.mid4, x.hi4⟩
  | 5 => ⟨x.lo5, x.mid5, x.hi5⟩
  | 6 => ⟨x.lo6, x.mid6, x.hi6⟩
  | _ => ⟨x.lo7, x.mid7, x.hi7⟩

/-- Eight nodes from a function of the lane index. -/
@[inline] def Nodes8.ofLanes (f : Nat → Node20) : Nodes8 :=
  let n0 := f 0
  let n1 := f 1
  let n2 := f 2
  let n3 := f 3
  let n4 := f 4
  let n5 := f 5
  let n6 := f 6
  let n7 := f 7
  ⟨n0.lo, n1.lo, n2.lo, n3.lo, n4.lo, n5.lo, n6.lo, n7.lo, n0.mid, n1.mid, n2.mid, n3.mid, n4.mid, n5.mid, n6.mid, n7.mid, n0.hi, n1.hi, n2.hi, n3.hi, n4.hi, n5.hi, n6.hi, n7.hi⟩

/-- A function of the lane index applied to each node. -/
@[inline] def Nodes8.mapLanes (f : Nat → Node20 → Node20) (x : Nodes8) : Nodes8 :=
  let y := x.unpack
  ofEight ⟨⟨f 0 y.lo.a, f 1 y.lo.b, f 2 y.lo.c, f 3 y.lo.d⟩,
    ⟨f 4 y.hi.a, f 5 y.hi.b, f 6 y.hi.c, f 7 y.hi.d⟩⟩

/-- The eight digests of an interleaved state, as rows. -/
@[inline] def lastNodes (w : Eight.Wide) : Nodes8 :=
  ⟨w.a00_0, w.a00_1, w.a00_2, w.a00_3, w.a00_4, w.a00_5, w.a00_6, w.a00_7,
   w.a01_0, w.a01_1, w.a01_2, w.a01_3, w.a01_4, w.a01_5, w.a01_6, w.a01_7,
   w.a02_0 &&& 0xFFFFFFFF, w.a02_1 &&& 0xFFFFFFFF, w.a02_2 &&& 0xFFFFFFFF, w.a02_3 &&& 0xFFFFFFFF, w.a02_4 &&& 0xFFFFFFFF, w.a02_5 &&& 0xFFFFFFFF, w.a02_6 &&& 0xFFFFFFFF, w.a02_7 &&& 0xFFFFFFFF⟩

/-- `continue8` returning rows. -/
def continueNodes (ts : Eight.Wide) : Eight.Wide → Nat → Nat → Nodes8
  | w, _, 0 => lastNodes w
  | w, i, n + 1 => continueNodes ts (nextState ts (digests w) i) (i + 1) n

/-- Eight chains, templates already interleaved, nodes as rows: the entry point for callers
that keep eight independent hashes in lanes throughout. -/
def runNodes (ts : Eight.Wide) (x : Nodes8) (start count : Nat) : Nodes8 :=
  match count with
  | 0 => x
  | n + 1 => continueNodes ts (nextState ts x.unpack start) (start + 1) n

@[inline] def templates (t : Nat → Packed) (j : Nat) : Four Packed :=
  ⟨t j, t (j + 1), t (j + 2), t (j + 3)⟩

def batch4 (t : Nat → Packed) (steps j : Nat) (xs : Four Node20) : Four Node20 :=
  Chain20.run (templates t j) xs 0 steps

/-- Build-time choice. Keeping the switch opaque ensures the proof covers
both schedules regardless of the host used to check the library. -/
opaque eightChains : Bool := by_elab
  return Lean.toExpr ((← Lean.getOptions).getBool `hashsig.eightChains false)

def batch8 (t : Nat → Packed) (steps j : Nat) (xs : Eight Node20) : Eight Node20 :=
  if eightChains then run ⟨templates t j, templates t (j + 4)⟩ xs 0 steps
  else ⟨batch4 t steps j xs.lo, batch4 t steps (j + 4) xs.hi⟩

/-- Two ten-lane SHAKE groups give eight 20-byte nodes. Emit in the original
order. A final unpaired group uses the four-way kernel. -/
@[specialize] def consume {α : Type}
    (four : Nat → Four Node20 → Four Node20) (eight : Nat → Eight Node20 → Eight Node20)
    (emit : Four Node20 → List α → List α) (finish : List Node20 → List α) :
    Nat → Nat → List UInt64 → List α
  | start, n + 2, a :: b :: c :: d :: e :: f :: g :: h :: i :: j ::
      k :: l :: m :: o :: p :: q :: r :: s :: t :: u :: rest =>
    let ys := eight start ⟨ShakeChains.unpackFour a b c d e f g h i j,
      ShakeChains.unpackFour k l m o p q r s t u⟩
    emit ys.lo (emit ys.hi (consume four eight emit finish (start + 8) n rest))
  | start, n, ws => finish (ShakeChains.consume four start n ws)

@[inline] def prepend {α : Type} (xs : Four α) (rest : List α) : List α :=
  xs.a :: xs.b :: xs.c :: xs.d :: rest

def endpoints (t : Nat → Packed) (steps groups : Nat) (data : List UInt8) : List Node20 :=
  consume (batch4 t steps) (batch8 t steps) prepend id 0 groups (ShakeChains.lanes data groups)

end FastKeccak.Chain8
