import Runner.Protocol
import Runner.Fast.Hex
import Fast.BatchVerify
import Fast.SigningBlock

open leanXMSS leanXMSS.Runner

def main (args : List String) : IO Unit := do
  let (cache, parallel) ← match args with
    | [] => pure (false, false)
    | ["--cache-block"] => pure (true, false)
    | ["--parallel"] => pure (false, true)
    | ["--cache-block", "--parallel"] | ["--parallel", "--cache-block"] => pure (true, true)
    | _ => throw (IO.userError "usage: fast [--cache-block] [--parallel]")
  let signBounded := fun previous limit key e m ↦
    if cache then Fast.signCachedUsing parallel previous limit key e m
    else if parallel then ((Fast.signCachedUsing true none limit key e m).1, none)
    else (Fast.signTriesWith limit key e m, none)
  run (none : Option Fast.SigningBlock) {
    keccak := Fast.keccak
    shake := Fast.shake
    signatureFromHex := Hex.fromHexBuffer
    verify := Fast.verifyBuffer
    verifyMany := fun xs ↦ Fast.verifyMany (xs.map fun (pk, m, sig) ↦ ⟨pk, m, sig⟩)
    keygen := Fast.keygenUsing parallel
    sign := fun previous key e m ↦
      let ((signature, _), next) := signBounded previous Spec.ATTEMPTS key e m
      (signature, next)
    signBounded := signBounded
    randomizerTries := Fast.randomizerTriesUsing parallel
  }
