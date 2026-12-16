module

public import HashSigTools.Fast.Chain18
public import HashSigTools.Fast.Shake

@[expose] public section

namespace FastKeccak.ShakeChains

open HashSigTools

/-- Only the 17 rate lanes of each SHAKE256 state contribute output. -/
def prependLanes (s : Packed) (rest : List UInt64) : List UInt64 :=
  s.a00 :: s.a01 :: s.a02 :: s.a03 :: s.a04 :: s.a05 :: s.a06 :: s.a07 ::
  s.a08 :: s.a09 :: s.a10 :: s.a11 :: s.a12 :: s.a13 :: s.a14 :: s.a15 :: s.a16 :: rest

def squeezeLanes : Nat → Packed → List UInt64
  | 0, s => prependLanes s []
  | n + 1, s => prependLanes s (squeezeLanes n (permute s))

/-- Nine little-endian lanes contain four consecutive 18-byte nodes. -/
@[inline] def unpackFour (a b c d e f g h i : UInt64) : Four Node18 :=
  ⟨⟨a, b, c.toUInt16⟩,
   ⟨(c >>> 16) ||| (d <<< 48), (d >>> 16) ||| (e <<< 48), (e >>> 16).toUInt16⟩,
   ⟨(e >>> 32) ||| (f <<< 32), (f >>> 32) ||| (g <<< 32), (g >>> 32).toUInt16⟩,
   ⟨(g >>> 48) ||| (h <<< 16), (h >>> 48) ||| (i <<< 16), (i >>> 48).toUInt16⟩⟩

/-- Consume the continuous lane stream in groups, including those that straddle
a rate boundary. Pass the original index of the first chain to each batch. -/
@[specialize] def consume (batch : Nat → Four Node18 → Four Node18) :
    Nat → Nat → List UInt64 → List Node18
  | start, n + 1, a :: b :: c :: d :: e :: f :: g :: h :: i :: rest =>
    let ys := batch start (unpackFour a b c d e f g h i)
    ys.a :: ys.b :: ys.c :: ys.d :: consume batch (start + 4) n rest
  | _, _, _ => []

def lanes (data : List UInt8) (groups : Nat) : List UInt64 :=
  let state := absorbWithPad Keccak.shakePadFirst
    (data.length / Keccak.rate) (pack (Vector.replicate 25 0)) data
  squeezeLanes ((groups * 72 - 1) / Keccak.rate) state

/-- Key generation starts every chain at step zero. Only the endpoints are
materialized as a list, ready for packed compression. -/
def endpoints (template : Nat → Packed) (steps groups : Nat) (data : List UInt8) : List Node18 :=
  consume (fun j nodes ↦ Chain18.run
    ⟨template j, template (j + 1), template (j + 2), template (j + 3)⟩ nodes 0 steps)
    0 groups (lanes data groups)

end FastKeccak.ShakeChains
