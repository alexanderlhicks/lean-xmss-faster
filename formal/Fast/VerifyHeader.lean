module

public import Fast.Tree

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- Pack the 18-byte public seed and 14-byte address prefix directly.
The layer and tree fields are zero in XMSS.
The domain byte and big-endian key-pair index finish the fourth lane. -/
def verifyHeader (P : Bytes) (kind keypair : Nat) : Packed :=
  if P.length = N then
    let (a, rest) := popWord P
    let (b, tail) := popWord rest
    let c := (tail.getD 0 0).toUInt64 ||| ((tail.getD 1 0).toUInt64 <<< 8)
    let d := (kind.toUInt8.toUInt64 <<< 24) ||| counterLane keypair
    ⟨a, b, c, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else singleInit (P ++ be 1 0 ++ be 8 0 ++ be 1 kind ++ be 4 keypair).toArray

end leanXMSS.Fast
