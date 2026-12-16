import Runner.Protocol
import Fast.SigningBlock

open leanXMSS leanXMSS.Runner

def main (args : List String) : IO Unit := do
  let cache ← match args with
    | [] => pure false
    | ["--cache-block"] => pure true
    | _ => throw (IO.userError "usage: fast [--cache-block]")
  run (none : Option Fast.SigningBlock) {
    keccak := Fast.keccak
    shake := Fast.shake
    verify := Fast.verify
    keygen := Fast.keygen
    keygenWith := Fast.keygenWith
    sign := fun previous key e m ↦
      if cache then
        let ((signature, _), next) := Fast.signCached previous Spec.ATTEMPTS key e m
        (signature, next)
      else (Fast.sign key e m, none)
    signBounded := fun previous limit key e m ↦
      if cache then Fast.signCached previous limit key e m
      else (Fast.signTriesWith limit Spec.CACHED Spec.H (2 ^ Spec.H) key e m, none)
    randomizerTries := Fast.randomizerTries
  }
