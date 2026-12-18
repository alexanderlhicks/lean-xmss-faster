module

public import HashSigTools.Fast.Four
public import HashSigTools.Fast.Compression

@[expose] public section

namespace FastKeccak.Chain20

/-- The step's four big-endian bytes sit at input bytes 38–41: the first two end lane 4 and the
last two start lane 5. -/
@[inline] def stepHigh (step : Nat) : UInt64 :=
  let w := step.toUInt32
  ((w >>> 24).toUInt8.toUInt64 <<< 48) ||| ((w >>> 16).toUInt8.toUInt64 <<< 56)

@[inline] def stepLow (step : Nat) : UInt64 :=
  let w := step.toUInt32
  (w >>> 8).toUInt8.toUInt64 ||| (w.toUInt8.toUInt64 <<< 8)

/-- Keccak's initial block for a 20-byte input node after a 42-byte header (a 20-byte public seed
and a 22-byte address). The template holds the header's first 38 bytes in lanes 0–4. The step
fills bytes 38–41, the node bytes 42–61, and the padding starts at byte 62. -/
@[inline] def chainBlock (template : Packed) (step : Nat) (node : Node20) : Packed :=
  { template with
    a04 := template.a04 ||| stepHigh step
    a05 := stepLow step ||| (node.lo <<< 16)
    a06 := (node.lo >>> 48) ||| (node.mid <<< 16)
    a07 := (node.mid >>> 48) ||| ((node.hi &&& 0xFFFFFFFF) <<< 16) ||| 0x1000000000000
    a16 := 0x8000000000000000 }

@[inline] def digestNode (state : Packed) : Node20 :=
  ⟨state.a00, state.a01, state.a02 &&& 0xFFFFFFFF⟩

def chainStep (template : Packed) (node : Node20) (step : Nat) : Node20 :=
  digestNode (permute (chainBlock template step node))

/-- Form the four padded inputs in lane order and keep the result in that layout. -/
@[inline] def nextState (ts : Four Packed) (vs : Four Node20) (i : Nat) : Wide :=
  permuteWide (interleave (chainBlock ts.a i vs.a) (chainBlock ts.b i vs.b)
    (chainBlock ts.c i vs.c) (chainBlock ts.d i vs.d))

@[inline] def digests (w : Wide) : Four Node20 :=
  ⟨digestNode (get0 w), digestNode (get1 w), digestNode (get2 w), digestNode (get3 w)⟩

/-- Only the first two lanes and the low 32 bits of the third lane of each digest feed the next
input. Keep all four chains in the same wide buffer. -/
def continue4 (ts : Four Packed) : Wide → Nat → Nat → Four Node20
  | w, _, 0 => digests w
  | w, i, n + 1 => continue4 ts (nextState ts (digests w) i) (i + 1) n

/-- Run a contiguous range of steps without constructing the range list. -/
def run (ts : Four Packed) (vs : Four Node20) (start count : Nat) : Four Node20 :=
  match count with
  | 0 => vs
  | n + 1 => continue4 ts (nextState ts vs start) (start + 1) n

end FastKeccak.Chain20
