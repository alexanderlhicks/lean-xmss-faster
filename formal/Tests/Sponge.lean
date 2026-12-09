import Tests.Vectors
import Proof.Transfer.Lanes
import Proof.Transfer.Sponge
import Proof.Generic.DigestBytes
import Proof.Generic.HashSignatures

/-!
# Known answers of the proofs' sponge

The sponge on bytes of `Proof/Transfer/Sponge.lean` (`Transfer.xofHashWith`), Keccak-256 and
SHAKE256 as one sponge, evaluated over Keccak-f[1600] against the known answers of
`Tests/Vectors.lean`; its padding and the padding's decoder on the same inputs; and the two hashes of
the proofs' scheme (`HashSig.OverPermutation.keccakHash` and `xofHash`), read as little-endian
numbers.
-/

namespace Tests

open leanXmss.Model leanXmss.Transfer

/-- Keccak-f[1600] on the bytes of the state. -/
def keccakFBytes (x : KState) : Id KState :=
  leanXmss.Lanes.KState.toRpm (leanXmss.Keccak.keccakF1600 (leanXmss.Lanes.KState.ofRpm x))

/-- The proofs' sponge over Keccak-f[1600]: the blocks it reads. -/
def xofHash (msg : XofInput) : List RateBytes := Id.run (xofHashWith keccakFBytes msg)

/-- The bytes of the blocks. -/
def xofBytes (msg : XofInput) : List UInt8 := (xofHash msg).flatMap Vector.toList

/-- The Keccak-256 digest of the proofs' sponge: the first 32 bytes of its one block. -/
def keccakOf (msg : List UInt8) : List UInt8 := (xofBytes (.inl msg)).take 32

/-! ## Keccak-256: the first 32 bytes on `.inl` -/

#guard keccakOf [] = hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

#guard keccakOf [0x61, 0x62, 0x63] =
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

#guard keccakRamps.all fun v ↦ keccakOf (ramp v.1) = v.2

#guard [0, 3, 135, 136, 300].all fun n ↦ (xofHash (.inl (ramp n))).length = 1

-- Mutation: one byte changed.
#guard keccakOf [0x61, 0x62, 0x64] ≠
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

/-! ## SHAKE256: the blocks on `.inr` -/

#guard (xofBytes (.inr ([], 0))).take 126 = shake126Empty

#guard (xofBytes (.inr ([0x61, 0x62, 0x63], 0))).take 126 = shake126Abc

#guard shake126Ramps.all fun v ↦ (xofBytes (.inr (ramp v.1, 0))).take 126 = v.2

-- Past the first block: `⌊(L - 1) / 136⌋ + 1` blocks for a read of `L` bytes.
#guard shakeLongRamps.all fun v ↦
  (xofHash (.inr (ramp v.1, (v.2.1 - 1) / 136))).length = (v.2.1 - 1) / 136 + 1 ∧
    (xofBytes (.inr (ramp v.1, (v.2.1 - 1) / 136))).take v.2.1 = v.2.2

-- A one-time key's 1,296 bytes of chain starts: 10 blocks.
#guard (xofHash (.inr (ramp 72, 9))).length = 10

#guard shakeWindows1296.all fun v ↦
  ((xofBytes (.inr (ramp 72, 9))).drop v.1).take v.2.length = v.2

/-! ## The padding: `⌊n / 136⌋ + 1` blocks for `n` bytes -/

-- One byte left in the last block: the first padding byte and `0x80` merge.
#guard padBytes 0x01 (ramp 135) = ramp 135 ++ [0x81]

#guard padBytes 0x1F (ramp 135) = ramp 135 ++ [0x9F]

#guard padBytes 0x01 (ramp 134) = ramp 134 ++ [0x01, 0x80]

-- A full block: a whole block of padding follows.
#guard padBytes 0x01 (ramp 136) = ramp 136 ++ [0x01] ++ List.replicate 134 0 ++ [0x80]

#guard padBytes 0x1F [] = [0x1F] ++ List.replicate 134 0 ++ [0x80]

/-! ## The two functions differ, and the padding's decoder tells them apart -/

#guard [0, 3, 72, 80, 84, 135, 136, 137].all fun n ↦
  xofHash (.inl (ramp n)) ≠ xofHash (.inr (ramp n, 0))

#guard [0, 3, 72, 84, 134, 135, 136, 137, 271, 272].all fun n ↦
  xofUnpad (xofPad (.inl (ramp n))) = some (.inl (ramp n)) ∧
    (xofPad (.inl (ramp n))).length = n / 136 + 1 ∧
      [0, 1, 4, 9].all fun i ↦
        xofUnpad (xofPad (.inr (ramp n, i))) = some (.inr (ramp n, i)) ∧
          xofPad (.inl (ramp n)) ≠ xofPad (.inr (ramp n, i)) ∧
            (xofPad (.inr (ramp n, i))).length = n / 136 + 1 + i

#guard [0, 3, 84, 134, 135, 136, 137, 271, 272, 300].all fun n ↦
  stripPad (padBytes 0x01 (ramp n)) = ramp n ∧ stripPad (padBytes 0x1F (ramp n)) = ramp n

-- A zero block after a Keccak-256 input, a zero block, and a block of the message without its
-- padding decode to nothing.
#guard xofUnpad (xofPad (.inl (ramp 3)) ++ [zeroBlock]) = none

#guard xofUnpad [zeroBlock] = none

#guard xofUnpad (toBlocks (ramp 136)) = none

/-! ## The two hashes of the proofs' scheme, little-endian -/

open leanXmss.HashSig in
/-- `H` over Keccak-f[1600]. -/
def hashOf (msg : List UInt8) : BitVec 256 :=
  Id.run (OverPermutation.keccakHash (m := Id) leanXmss.Keccak.keccakF1600 msg)

open leanXmss.HashSig in
/-- SHAKE256 of the proofs' scheme over Keccak-f[1600], read to `read.bytes` bytes. -/
def xofOf (msg : List UInt8) (read : XofRead) : XofOutput :=
  Id.run (OverPermutation.xofHash (m := Id) leanXmss.Keccak.keccakF1600 msg read)

#guard [0, 3, 135, 136, 137, 300].all fun n ↦
  leanXmss.HashSig.littleEndianBytes 32 (hashOf (ramp n)) = keccakOf (ramp n)

#guard [0, 3, 135, 136, 137, 300].all fun n ↦
  digestBytesEquivBitVec ((xofHash (.inl (ramp n))).headD (Vector.replicate 136 0)).digest =
    hashOf (ramp n)

-- `H("abc")` modulo `2^64`: the first eight bytes `4e 03 65 7a ea 45 a9 4f`, least significant first.
#guard (hashOf [0x61, 0x62, 0x63]).toNat % 2 ^ 64 = 0x4fa945ea7a65034e

-- SHAKE256 read to the keys' 50 bytes and to a one-time key's 1,296: the bytes read, little-endian,
-- the rest zero.
#guard (leanXmss.HashSig.littleEndianBytes 1296 (xofOf (ramp 72) .keys)).take 50 =
    (xofBytes (.inr (ramp 72, 0))).take 50 ∧
  (leanXmss.HashSig.littleEndianBytes 1296 (xofOf (ramp 72) .keys)).drop 50 = List.replicate 1246 0

#guard leanXmss.HashSig.littleEndianBytes 1296 (xofOf (ramp 72) .chains) =
  (xofBytes (.inr (ramp 72, 9))).take 1296

end Tests
