import Runner.Reference.Trace

open leanXMSS leanXMSS.Spec leanXMSS.Runner

def main : IO Unit :=
  let f := Keccak.keccakF1600
  run () {
    keccak := Ref.keccak f
    shake := Ref.shake f
    signatureFromHex := fromHex
    verify := Ref.verify f
    verifyMany := List.map fun (pk, m, sig) ↦ Ref.verify f pk m sig
    verifyTrace := some Reference.verifyTrace
    keygen := Ref.keygen f
    sign := fun _ key e m ↦ (Ref.sign f key e m, ())
    signBounded := fun _ limit key e m ↦ (Ref.signTriesWith f limit key e m, ())
    randomizerTries := Ref.randomizerTries f
  }
