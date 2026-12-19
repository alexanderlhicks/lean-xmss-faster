module

public import HashSigTools.Fast.SingleBlock

@[expose] public section

namespace FastKeccak

/-- A 20-byte hash value in little-endian lanes: bytes 0–7, 8–15, and 16–19 in the low half of
`hi`. Readers mask the high half, and writers ignore it. -/
structure Node20 where
  lo : UInt64
  mid : UInt64
  hi : UInt64

namespace Compression
open HashSigTools

abbrev Bytes := List UInt8

def wordBytes (word : UInt64) : Bytes :=
  [word.toUInt8, (word >>> 8).toUInt8, (word >>> 16).toUInt8, (word >>> 24).toUInt8,
    (word >>> 32).toUInt8, (word >>> 40).toUInt8, (word >>> 48).toUInt8, (word >>> 56).toUInt8]

def writeNode (node : Node20) : Bytes :=
  wordBytes node.lo ++ wordBytes node.mid ++
    [node.hi.toUInt8, (node.hi >>> 8).toUInt8, (node.hi >>> 16).toUInt8, (node.hi >>> 24).toUInt8]

/-- Two 20-byte nodes fill five lanes. -/
@[inline] def packTwo (a b : Node20) (rest : List UInt64) : List UInt64 :=
  a.lo :: a.mid :: ((a.hi &&& (0xFFFFFFFF : UInt64)) ||| (b.lo <<< 32)) ::
    ((b.lo >>> 32) ||| (b.mid <<< 32)) :: ((b.mid >>> 32) ||| (b.hi <<< 32)) :: rest

/-- The lanes of an even number of nodes. -/
def pairWords : List Node20 → List UInt64
  | a :: b :: rest => packTwo a b (pairWords rest)
  | _ => []

/-- The two low bytes of a lane. -/
def twoBytes (w : UInt64) : Bytes := [w.toUInt8, (w >>> 8).toUInt8]

/-- The lanes of the two low bytes of `carry` followed by the bytes of `ws`, and the lane whose
two low bytes are left over. A 42-byte header leaves every node stream two bytes past a lane
boundary. -/
def shift16 (carry : UInt64) : List UInt64 → List UInt64 × UInt64
  | [] => ([], carry)
  | w :: rest =>
    let (lanes, tail) := shift16 (w >>> 48) rest
    (((carry &&& (0xFFFF : UInt64)) ||| (w <<< 16)) :: lanes, tail)

def prefixWords : Nat → Bytes → List UInt64 → List UInt64
  | 0, _, rest => rest
  | n + 1, bytes, rest =>
    let (w, tail) := popWord bytes
    w :: prefixWords n tail rest

/-- The last block of a stream of full lanes `ws` and the two low bytes of `tail`. The first
padding byte follows those two bytes and the last ends lane 16. Streams of one or three full
lanes (XMSS and SPHINCS WOTS keys) have their own block; others use the byte sponge. -/
def finishTail (state : Packed) (ws : List UInt64) (tail : UInt64) : Packed :=
  let t : UInt64 := (tail &&& (0xFFFF : UInt64)) ||| 0x10000
  match ws with
  | [w0] =>
    permute (xorRate state ⟨w0, t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | [w0, w1, w2] =>
    permute (xorRate state ⟨w0, w1, w2, t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | rest =>
    let bytes := rest.flatMap wordBytes ++ twoBytes tail
    absorbPacked (bytes.length / Keccak.rate) state bytes

/-- Absorb complete rate blocks directly from lanes, then the two-byte tail. -/
def absorbTail (state : Packed) : List UInt64 → UInt64 → Packed
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: w9 :: w10 ::
      w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest, tail =>
    let block : Packed := ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, w15, w16, 0, 0, 0, 0, 0, 0, 0, 0⟩
    absorbTail (permute (xorRate state block)) rest tail
  | ws, tail => finishTail state ws tail

/-- The two header bytes after its five lanes. -/
def headerCarry (header : Bytes) : UInt64 :=
  (header.getD 40 0).toUInt64 ||| ((header.getD 41 0).toUInt64 <<< 8)

/-- Compress a 42-byte public seed and address followed by an even number of nodes, without
serializing them. Other widths use the byte sponge. -/
def digest (header : Bytes) (nodes : List Node20) : Keccak.Digest256 :=
  if header.length = 42 ∧ nodes.length % 2 = 0 then
    let (lanes, tail) := shift16 (headerCarry header) (pairWords nodes)
    packedDigest (absorbTail (pack (Vector.replicate 25 0)) (prefixWords 5 header lanes) tail)
  else keccak256Short (header ++ nodes.flatMap writeNode)

end Compression
end FastKeccak
