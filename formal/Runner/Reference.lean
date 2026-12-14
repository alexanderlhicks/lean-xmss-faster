import Runner.Protocol

open leanXMSS leanXMSS.Spec leanXMSS.Runner

def main : IO Unit :=
  let f := Keccak.keccakF1600
  run {
    keccak := Ref.keccak f
    shake := Ref.shake f
    verify := Ref.verify f
    keygen := Ref.keygen f
    keygenWith := Ref.keygenWith f
    sign := Ref.sign f
  }
