import Tests.Vectors
import Proof.Transfer.Lanes
import Proof.Transfer.Sponge
import Proof.Generic.HashSignatures

/-!
# Known answers of the proofs' sponge

The Keccak-256 sponge on bytes of `Proof/Transfer/Sponge.lean` (`Transfer.keccak256With`),
evaluated over Keccak-f[1600] against the known answers of `Tests/Vectors.lean`; its padding and
the padding's decoder on the same inputs; and the hash `H` of the proofs' scheme
(`HashSig.OverPermutation.keccakHash`), the digest read as a little-endian number.
-/

namespace Tests

open leanXmss.Model leanXmss.Transfer

/-- Keccak-f[1600] on the bytes of the state. -/
def keccakFBytes (x : KState) : Id KState :=
  leanXmss.Lanes.KState.toRpm (leanXmss.Keccak.keccakF1600 (leanXmss.Lanes.KState.ofRpm x))

/-- The proofs' sponge over Keccak-f[1600]: the 32 bytes of the digest. -/
def keccakOf (msg : List UInt8) : List UInt8 :=
  (Id.run (leanXmss.Transfer.keccak256With keccakFBytes msg)).toList

/-- A block of zeros. -/
def zeroBlock : KBlock := KBlock.ofBytes []

/-! ## Keccak-256 -/

#guard keccakOf [] = hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

#guard keccakOf [0x61, 0x62, 0x63] =
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

#guard keccakRamps.all fun v ↦ keccakOf (ramp v.1) = v.2

-- Mutation: one byte changed.
#guard keccakOf [0x61, 0x62, 0x64] ≠
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

/-! ## The padding: `⌊n / 136⌋ + 1` blocks for `n` bytes -/

#guard [0, 3, 84, 134, 135, 136, 137, 271, 272, 300].all fun n ↦
  (keccakPad (ramp n)).length = n / 136 + 1 ∧ (keccakPadBytes (ramp n)).length = 136 * (n / 136 + 1)

-- One byte left in the last block: `0x01` and `0x80` merge into `0x81`.
#guard keccakPadBytes (ramp 135) = ramp 135 ++ [0x81]

#guard keccakPadBytes (ramp 134) = ramp 134 ++ [0x01, 0x80]

-- A full block: a whole block of padding follows.
#guard keccakPadBytes (ramp 136) = ramp 136 ++ [0x01] ++ List.replicate 134 0 ++ [0x80]

#guard keccakPadBytes [] = [0x01] ++ List.replicate 134 0 ++ [0x80]

/-! ## The padding's decoder -/

#guard [0, 3, 84, 134, 135, 136, 137, 271, 272, 300].all fun n ↦
  keccakUnpad (keccakPad (ramp n)) = some (ramp n) ∧ stripPad (keccakPadBytes (ramp n)) = ramp n

-- A zero block after a padded message, a zero block, no block, and a block of the message without
-- its padding decode to nothing.
#guard keccakUnpad (keccakPad (ramp 3) ++ [zeroBlock]) = none

#guard keccakUnpad [zeroBlock] = none

#guard keccakUnpad [] = none

#guard keccakUnpad (toBlocks (ramp 136)) = none

/-! ## The hash `H`: the digest's 32 bytes, little-endian -/

/-- `H` over Keccak-f[1600]. -/
def hashOf (msg : List UInt8) : BitVec 256 :=
  Id.run (leanXmss.HashSig.OverPermutation.keccakHash (m := Id) leanXmss.Keccak.keccakF1600 msg)

#guard [0, 3, 135, 136, 137, 300].all fun n ↦
  leanXmss.HashSig.littleEndianBytes 32 (hashOf (ramp n)) = keccakOf (ramp n)

#guard [0, 3, 135, 136, 137, 300].all fun n ↦
  SufCma.digestBytesEquivBitVec (Id.run (leanXmss.Transfer.keccak256With keccakFBytes (ramp n))) =
    hashOf (ramp n)

-- `H("abc")` modulo `2^64`: the first eight bytes `4e 03 65 7a ea 45 a9 4f`, least significant first.
#guard (hashOf [0x61, 0x62, 0x63]).toNat % 2 ^ 64 = 0x4fa945ea7a65034e

end Tests
