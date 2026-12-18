module

public import Fast.Tree

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The public seed and address prefix (layer and tree zero) in the first lanes of a single block. -/
def verifyHeader (P : Bytes) (kind keypair : Nat) : Packed :=
  singleInit (headerPrefix P kind keypair).toArray

end leanXMSS.Fast
