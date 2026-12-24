module

public import Fast.Tree

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

@[inline] def headerWord (a b c d e f g h : UInt8) : UInt64 :=
  a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
    (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)

/-- The layer and tree fields are zero. Bytes 29–33 hold the kind and
the big-endian key-pair index across lanes 3 and 4. -/
def verifyHeader (P : Bytes) (kind keypair : Nat) : Packed :=
  match P with
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t] =>
    ⟨headerWord a b c d e f g h, headerWord i j k l m n o p, headerWord q r s t 0 0 0 0,
     headerWord 0 0 0 0 0 kind.toUInt8 (keypair >>> 24).toUInt8 (keypair >>> 16).toUInt8,
     (keypair >>> 8).toUInt8.toUInt64 ||| (keypair.toUInt8.toUInt64 <<< 8),
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  | _ => singleInit (headerPrefix P kind keypair).toArray

end leanXMSS.Fast
