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
  }
