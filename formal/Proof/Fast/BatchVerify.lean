module

public import Fast.BatchVerify
public import Proof.Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec

theorem Verification.verify_eq (x : Verification) :
    x.verify = Ref.verify Keccak.keccakF1600 x.pk x.message x.signature.data.toList :=
  verifyBuffer_eq x.pk x.message x.signature

theorem verifyMany_eq (xs : List Verification) : verifyMany xs = xs.map Verification.verify :=
  rfl

end leanXMSS.Fast
