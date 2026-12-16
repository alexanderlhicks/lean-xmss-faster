module

public import HashSigTools.Fast.Four
public import HashSigTools.Fast.Compression

@[expose] public section

namespace FastKeccak.Chain18

def counterLane (step : Nat) : UInt64 :=
  ((step >>> 24).toUInt8.toUInt64 <<< 32) |||
  ((step >>> 16).toUInt8.toUInt64 <<< 40) |||
  ((step >>> 8).toUInt8.toUInt64 <<< 48) |||
  (step.toUInt8.toUInt64 <<< 56)

/-- Keccak's initial block for an 18-byte input node. The template occupies lanes 0–4.
The counter fills the rest of lane 4 and the padding starts after byte 57. -/
@[inline] def chainBlock (template : Packed) (step : Nat) (node : Node18) : Packed :=
  { template with
    a04 := template.a04 ||| counterLane step
    a05 := node.lo
    a06 := node.mid
    a07 := node.hi.toUInt64 ||| 0x10000
    a16 := 0x8000000000000000 }

@[inline] def digestNode (state : Packed) : Node18 :=
  ⟨state.a00, state.a01, state.a02.toUInt16⟩

def chainStep (template : Packed) (node : Node18) (step : Nat) : Node18 :=
  digestNode (permute (chainBlock template step node))

/-- Form the four padded inputs in lane order and keep the result in that layout. -/
@[inline] def nextState (ts : Four Packed) (vs : Four Node18) (i : Nat) : Wide :=
  permuteWide (interleave (chainBlock ts.a i vs.a) (chainBlock ts.b i vs.b)
    (chainBlock ts.c i vs.c) (chainBlock ts.d i vs.d))

@[inline] def digests (w : Wide) : Four Node18 :=
  ⟨digestNode (get0 w), digestNode (get1 w), digestNode (get2 w), digestNode (get3 w)⟩

/-- Only the first two lanes and the low 16 bits of the third lane of each
digest feed the next input. Keep all four chains in the same wide buffer. -/
def continue4 (ts : Four Packed) : Wide → Nat → Nat → Four Node18
  | w, _, 0 => digests w
  | w, i, n + 1 => continue4 ts (nextState ts (digests w) i) (i + 1) n

/-- Run a contiguous range of steps without constructing the range list. -/
def run (ts : Four Packed) (vs : Four Node18) (start count : Nat) : Four Node18 :=
  match count with
  | 0 => vs
  | n + 1 => continue4 ts (nextState ts vs start) (start + 1) n

end FastKeccak.Chain18
