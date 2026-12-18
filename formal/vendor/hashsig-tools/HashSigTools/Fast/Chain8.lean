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
