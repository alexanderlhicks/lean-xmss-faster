import Runner.Protocol
import Fast.Driver

open leanXMSS leanXMSS.Runner

def main : IO Unit :=
  run {
    keccak := Fast.keccak
    shake := Fast.shake
    verify := Fast.verify
    keygen := Fast.keygen
    keygenWith := Fast.keygenWith
    sign := Fast.sign
    signBounded := fun limit ↦ Fast.signTriesWith limit Spec.CACHED Spec.H (2 ^ Spec.H)
    randomizerTries := Fast.randomizerTries
  }
