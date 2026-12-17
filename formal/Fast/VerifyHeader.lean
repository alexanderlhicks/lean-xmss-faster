module

public import Fast.Tree

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The first three lanes are shared by all verification addresses.
Only the low two bytes of the third lane come from the public seed. -/
structure VerifySeed where
  lo : UInt64
  mid : UInt64
  tail : UInt64

@[inline] def readVerifySeed (P : Bytes) : VerifySeed :=
  let (a, rest) := popWord P
  let (b, tail) := popWord rest
  ⟨a, b, (tail.getD 0 0).toUInt64 ||| ((tail.getD 1 0).toUInt64 <<< 8)⟩

/-- Layer and tree are zero in XMSS. The domain and big-endian key-pair
index occupy the fourth lane. -/
@[inline] def VerifySeed.header (s : VerifySeed) (kind keypair : Nat) : Packed :=
  let d := (kind.toUInt8.toUInt64 <<< 24) ||| counterLane keypair
  ⟨s.lo, s.mid, s.tail, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def verifyHeader (P : Bytes) (kind keypair : Nat) : Packed :=
  if P.length = N then (readVerifySeed P).header kind keypair
  else singleInit (P ++ be 1 0 ++ be 8 0 ++ be 1 kind ++ be 4 keypair).toArray

end leanXMSS.Fast
