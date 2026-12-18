module

public import Fast.VerifyHeader
public import Proof.Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem verifyHeader_eq (P : Bytes) (kind keypair : Nat) :
    verifyHeader P kind keypair = singleInit (headerPrefix P kind keypair).toArray :=
  rfl

end leanXMSS.Fast
