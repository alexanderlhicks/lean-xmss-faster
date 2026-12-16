module

public import HashSigTools.Fast.SingleBlock

@[expose] public section

namespace FastKeccak

structure Node18 where
  lo : UInt64
  mid : UInt64
  hi : UInt16

namespace Compression
open HashSigTools

abbrev Bytes := List UInt8

def wordBytes (word : UInt64) : Bytes :=
  [word.toUInt8, (word >>> 8).toUInt8, (word >>> 16).toUInt8, (word >>> 24).toUInt8,
    (word >>> 32).toUInt8, (word >>> 40).toUInt8, (word >>> 48).toUInt8, (word >>> 56).toUInt8]

def writeNode (node : Node18) : Bytes :=
  wordBytes node.lo ++ wordBytes node.mid ++
    [node.hi.toUInt8, (node.hi >>> 8).toUInt8]

/-- Four 18-byte nodes fill nine lanes exactly. Each group starts on a lane boundary. -/
def packFour (a b c d : Node18) (rest : List UInt64) : List UInt64 :=
  a.lo :: a.mid ::
  (a.hi.toUInt64 ||| (b.lo <<< 16)) ::
  ((b.lo >>> 48) ||| (b.mid <<< 16)) ::
  ((b.mid >>> 48) ||| (b.hi.toUInt64 <<< 16) ||| (c.lo <<< 32)) ::
  ((c.lo >>> 32) ||| (c.mid <<< 32)) ::
  ((c.mid >>> 32) ||| (c.hi.toUInt64 <<< 32) ||| (d.lo <<< 48)) ::
  ((d.lo >>> 16) ||| (d.mid <<< 48)) ::
  ((d.mid >>> 16) ||| (d.hi.toUInt64 <<< 48)) :: rest

def groupWords : List Node18 → List UInt64
  | a :: b :: c :: d :: rest => packFour a b c d (groupWords rest)
  | _ => []

def prefixWords : Nat → Bytes → List UInt64 → List UInt64
  | 0, _, rest => rest
  | n + 1, bytes, rest =>
    let (w, tail) := popWord bytes
    w :: prefixWords n tail rest

/-- The five header lanes and groups of nine endpoint lanes leave one lane
for SPHINCS WOTS, seven for FORS and fourteen for XMSS WOTS. The first
padding byte follows the last lane and the final byte ends lane 16. -/
def finishWords (state : Packed) : List UInt64 → Packed
  | [w0] =>
    permute (xorRate state ⟨w0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | [w0, w1, w2, w3, w4, w5, w6] =>
    permute (xorRate state ⟨w0, w1, w2, w3, w4, w5, w6, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13] =>
    permute (xorRate state ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, 1, 0,
      0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | tail =>
    let bytes := tail.flatMap wordBytes
    absorbPacked (bytes.length / Keccak.rate) state bytes

/-- Absorb complete rate blocks directly from lanes. -/
def absorbWords (state : Packed) : List UInt64 → Packed
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: w9 :: w10 ::
      w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest =>
    let block : Packed := ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, w15, w16, 0, 0, 0, 0, 0, 0, 0, 0⟩
    absorbWords (permute (xorRate state block)) rest
  | tail => finishWords state tail

/-- Compress a public seed and address followed by the ordered nodes.
Unusual widths and partial groups use the byte-oriented sponge. -/
def digest (header : Bytes) (nodes : List Node18) : Keccak.Digest256 :=
  if header.length = 40 ∧ nodes.length % 4 = 0 then
    packedDigest (absorbWords (pack (Vector.replicate 25 0))
      (prefixWords 5 header (groupWords nodes)))
  else keccak256Short (header ++ nodes.flatMap writeNode)

end Compression
end FastKeccak
