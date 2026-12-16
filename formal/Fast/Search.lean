module

public import Fast.Hashes

@[expose] public section

/-!
# The randomizer search on the packed state

The signer tries randomizers `R` until the digest of `R ‖ P ‖ root ‖ FRAME ‖ m ‖ e` has digits of sum
`T`. With 18-byte `P` and `root` and a 36-byte message that input is 122 bytes: one Keccak block in
which only the first 18 bytes change between tries. `searchTemplate` packs the block once with those
bytes zero; each try writes `R` into lanes 0, 1 and the low half of lane 2, permutes, and sums the
digits of the digest's first 18 bytes straight from its lanes. `Proof/Fast/Search.lean` proves each
try equal to the reference's `digits`.
-/

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The sum of a byte's four 2-bit digits. -/
@[inline] def byteSum (b : UInt8) : Nat :=
  b.toNat / 64 % 4 + b.toNat / 16 % 4 + b.toNat / 4 % 4 + b.toNat % 4

/-- The digit sum of a lane's eight bytes, in `wordBytes` order. -/
@[inline] def wordSum (w : UInt64) : Nat :=
  byteSum w.toUInt8 + byteSum (w >>> 8).toUInt8 + byteSum (w >>> 16).toUInt8 +
    byteSum (w >>> 24).toUInt8 + byteSum (w >>> 32).toUInt8 + byteSum (w >>> 40).toUInt8 +
    byteSum (w >>> 48).toUInt8 + byteSum (w >>> 56).toUInt8

/-- The sum of the `V = 72` digits: those of the digest's first 18 bytes. -/
def digestSum (s : Packed) : Nat :=
  wordSum s.a00 + wordSum s.a01 + byteSum s.a02.toUInt8 + byteSum (s.a02 >>> 8).toUInt8

/-- The packed digest input with its first 18 bytes zero: everything but the randomizer. -/
def searchTemplate (P root : Bytes) (e : Nat) (m : Bytes) : Packed :=
  sparseInit (List.replicate N 0 ++ (P ++ root ++ FRAME ++ m ++ be 4 e))

/-- The template with the 18 bytes of `R` in place. -/
@[inline] def withRandomizer (template : Packed) (R : Bytes) : Packed :=
  let r := R.toArray
  { template with
    a00 := readWord r 0
    a01 := readWord r 8
    a02 := template.a02 ||| (byte r 16 ||| byte r 17 <<< 8) }

/-- The byte of `w` from bit `s` on. -/
@[inline] def laneByte (w s : UInt64) : UInt64 := (w >>> s) &&& 0xff

/-- The eight bytes of a lane in the other order, in the term order of `readWord`. -/
@[inline] def swapBytes (w : UInt64) : UInt64 :=
  laneByte w 56 <<< 0 ||| laneByte w 48 <<< 8 ||| laneByte w 40 <<< 16 ||| laneByte w 32 <<< 24 |||
    laneByte w 24 <<< 32 ||| laneByte w 16 <<< 40 ||| laneByte w 8 <<< 48 ||| laneByte w 0 <<< 56

/-- `withRandomizer template (be N v)`, read from the number: its top eight bytes fill lane 0, the next
eight lane 1, and the last two the low half of lane 2. -/
@[inline] def withNumber (template : Packed) (v : Nat) : Packed :=
  let low := (v >>> 0).toUInt64
  { template with
    a00 := swapBytes (v >>> 80).toUInt64
    a01 := swapBytes (v >>> 16).toUInt64
    a02 := template.a02 ||| (laneByte low 8 ||| laneByte low 0 <<< 8) }

/-- `2 ^ (8 N)`: the randomizers are taken modulo it. -/
def randomizerModulus : Nat := 2 ^ (8 * N)

/-- Try the randomizers `base + counter`, `base + counter + 1`, … (modulo `2^(8 N)`), counting tries. -/
def searchLoop (template : Packed) (base : Nat) :
    (remaining counter tried : Nat) → Option Bytes × Nat
  | 0, _, tried => (none, tried)
  | remaining + 1, counter, tried =>
    let v := (base + counter) % randomizerModulus
    if digestSum (permute (withNumber template v)) = T then (some (be N v), tried + 1)
    else searchLoop template base remaining (counter + 1) (tried + 1)

end leanXMSS.Fast
