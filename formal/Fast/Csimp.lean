module

public import HashSigTools.Fast.Csimp
public import Statements.Implementation

/-!
# Opt-in compiler substitution of the reference by the fast implementation

Importing this module makes Lean's compiler run the fast implementation wherever code compiled
afterwards names the reference at Keccak-f[1600]. Each `@[csimp]` theorem is a proved equality,
for every input, so results are unchanged. See [README.md](README.md).

- `Spec.Ref.F1600.keygen`, `sign`, `signTriesWith`, `randomizerTries`, `verify`,
  `keccak` and `shake` are the reference functions at Keccak-f[1600], as the reference runner
  computes them. Each becomes the corresponding fast function.
- `HashSigTools.Fast.Csimp` substitutes the shared readable Keccak functions, so code that passes
  `Keccak.keccakF1600` to a `Spec.Ref` function keeps the reference's structure and runs the packed
  permutation.

Code compiled before the import, including the reference runner, is unchanged. Neither runner
may import this module.
-/

@[expose] public section

namespace leanXMSS.Spec.Ref.F1600

def keccak (data : Bytes) : Bytes := Ref.keccak Keccak.keccakF1600 data

def shake (data : Bytes) (length : Nat) : Bytes := Ref.shake Keccak.keccakF1600 data length

def keygen (S : Bytes) (b : Nat) : Bytes × SecretKey := Ref.keygen Keccak.keccakF1600 S b

def sign (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes := Ref.sign Keccak.keccakF1600 sk e m

def signTriesWith (limit : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes × Nat :=
  Ref.signTriesWith Keccak.keccakF1600 limit sk e m

def randomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    Option (Bytes × List Nat) × Nat :=
  Ref.randomizerTries Keccak.keccakF1600 P root e m base limit start

def verify (pk m sig : Bytes) : Bool := Ref.verify Keccak.keccakF1600 pk m sig

@[csimp] theorem keccak_csimp : @keccak = @Fast.keccak := by
  funext data
  exact congrFun Fast.keccak_eq.symm data

@[csimp] theorem shake_csimp : @shake = @Fast.shake := by
  funext data length
  exact congrFun (congrFun Fast.shake_eq.symm data) length

@[csimp] theorem keygen_csimp : @keygen = @Fast.keygen := by
  funext S b
  exact (Fast.keygen_eq S b).symm

@[csimp] theorem sign_csimp : @sign = @Fast.sign := by
  funext sk e m
  exact (Fast.sign_eq sk e m).symm

@[csimp] theorem signTriesWith_csimp : @signTriesWith = @Fast.signTriesWith := by
  funext limit sk e m
  exact (Fast.signTriesWith_eq limit sk e m).symm

@[csimp] theorem randomizerTries_csimp : @randomizerTries = @Fast.randomizerTries := by
  funext P root e m base limit start
  exact (Fast.randomizerTries_eq P root e m base limit start).symm

@[csimp] theorem verify_csimp : @verify = @Fast.verify := by
  funext pk m sig
  exact (Fast.verify_eq pk m sig).symm

end leanXMSS.Spec.Ref.F1600
