module

public import Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- Consume five lanes from a 40-byte field of the digest input. -/
@[inline] def popFive (xs : Bytes) :=
  let (a,t) := popWord xs
  let (b,t) := popWord t
  let (c,t) := popWord t
  let (d,t) := popWord t
  let (e,t) := popWord t
  ((a,b,c,d,e),t)

/-- The randomizer and public seed, root and frame, and message each
fill five whole words. Four big-endian index bytes precede the padding. -/
def messageBlock (x y m : Bytes) (e : Nat) : Packed :=
  let (a,b,c,d,f) := (popFive x).1
  let (g,h,i,j,k) := (popFive y).1
  let (l,n,o,p,q) := (popFive m).1
  let r := headerWord (e >>> 24).toUInt8 (e >>> 16).toUInt8 (e >>> 8).toUInt8 e.toUInt8 1 0 0 0
  ⟨a,b,c,d,f,g,h,i,j,k,l,n,o,p,q,r,0x8000000000000000,0,0,0,0,0,0,0,0⟩

def messageDigest (P root : Bytes) (e : Nat) (m R : Bytes) : Keccak.Digest256 :=
  if R.length = N ∧ P.length = N ∧ root.length = N ∧ m.length = MSG_LEN then
    packedDigest (permute (messageBlock (R ++ P) (root ++ FRAME) m e))
  else keccak256Short (Gen.digestInput P root e m R)

end leanXMSS.Fast
