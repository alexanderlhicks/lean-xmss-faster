import Runner.Reference.Trace

open leanXMSS leanXMSS.Spec leanXMSS.Runner

def main : IO Unit :=
  let f := Keccak.keccakF1600
  run {
    keccak := Ref.keccak f
    shake := Ref.shake f
    verify := Ref.verify f
    verifyTrace := some Reference.verifyTrace
    keygen := Ref.keygen f
    keygenWith := Ref.keygenWith f
    sign := Ref.sign f
    signBounded := fun limit ↦ Ref.signTriesWith f limit CACHED H (2 ^ H)
    randomizerTries := Ref.randomizerTries f
  }
