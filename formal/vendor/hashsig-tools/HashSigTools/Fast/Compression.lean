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

end Compression
end FastKeccak
