module

public import HashSigTools.Proof.Keccak
public import HashSigTools.Proof.Shake
public import HashSigTools.Proof.SingleBlock

/-!
# Opt-in compiler substitution of the readable Keccak functions

Importing this module makes Lean's compiler replace the readable `Keccak.keccakF1600`,
`Keccak.keccak256` and `Keccak.shake256` by their packed versions in code compiled
afterwards. Each `@[csimp]` theorem is the proved equality of the two functions, so the
substitution changes speed, not results.

Code that was compiled before this import, for example `Keccak.keccak256` itself or a
consumer's reference runner, keeps the readable functions. The runner import checks reject
this module in either runner: it imports `HashSigTools.Proof`, which no runner may import,
and the reference runner may not import any `@[csimp]` theorem.
-/

@[expose] public section

open HashSigTools

namespace FastKeccak

@[csimp] theorem keccakF1600_csimp : @Keccak.keccakF1600 = @FastKeccak.keccakF1600 :=
  keccakF1600_eq.symm

@[csimp] theorem keccak256_csimp : @Keccak.keccak256 = @FastKeccak.keccak256Short := by
  funext data
  rw [keccak256Short_eq, keccak256Array_eq, keccakF1600_eq]
  rfl

@[csimp] theorem shake256_csimp : @Keccak.shake256 = @FastKeccak.shake256 := by
  funext data size
  rw [shake256_eq, keccakF1600_eq]
  rfl

end FastKeccak
