module

public import Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- One verification request; the signature carries its leaf index. -/
structure Verification where
  pk : Bytes
  message : Bytes
  signature : ByteArray

def Verification.verify (x : Verification) : Bool :=
  verifyBuffer x.pk x.message x.signature

/-- Each signature on its own. Sharing compression and the path climb across eight signatures
awaits the 42-byte header layout. -/
def verifyMany (xs : List Verification) : List Bool :=
  xs.map Verification.verify

end leanXMSS.Fast
