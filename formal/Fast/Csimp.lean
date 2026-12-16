module

public import HashSigTools.Fast.Csimp
public import Statements.Implementation

/-!
# Opt-in compiler substitution of the reference by the fast implementation

Importing this module makes Lean's compiler run the fast implementation wherever code compiled
afterwards names the reference at Keccak-f[1600]. Each `@[csimp]` theorem is a proved equality,
for every input, so results are unchanged. See [README.md](README.md).

- `Spec.Ref.F1600.keygen`, `keygenWith`, `sign`, `signTriesWith`, `randomizerTries`, `verify`,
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

def keygenWith (count height cached : Nat) (S : Bytes) : Bytes × SecretKey :=
  Ref.keygenWith Keccak.keccakF1600 count height cached S

def keygen (S : Bytes) : Bytes × SecretKey := Ref.keygen Keccak.keccakF1600 S

def sign (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes := Ref.sign Keccak.keccakF1600 sk e m

def signTriesWith (limit cached height bound : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) :
    Option Bytes × Nat :=
  Ref.signTriesWith Keccak.keccakF1600 limit cached height bound sk e m

def randomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    Option (Bytes × List Nat) × Nat :=
  Ref.randomizerTries Keccak.keccakF1600 P root e m base limit start

def verify (pk : Bytes) (e : Nat) (m sig : Bytes) : Bool := Ref.verify Keccak.keccakF1600 pk e m sig

@[csimp] theorem keccak_csimp : @keccak = @Fast.keccak := by
  funext data
  exact congrFun Fast.keccak_eq.symm data

@[csimp] theorem shake_csimp : @shake = @Fast.shake := by
  funext data length
  exact congrFun (congrFun Fast.shake_eq.symm data) length

@[csimp] theorem keygenWith_csimp : @keygenWith = @Fast.keygenWith := by
  funext count height cached S
  exact (Fast.keygenWith_eq count height cached S).symm

@[csimp] theorem keygen_csimp : @keygen = @Fast.keygen := by
  funext S
  exact (Fast.keygen_eq S).symm

@[csimp] theorem sign_csimp : @sign = @Fast.sign := by
  funext sk e m
  exact (Fast.sign_eq sk e m).symm

@[csimp] theorem signTriesWith_csimp : @signTriesWith = @Fast.signTriesWith := by
  funext limit cached height bound sk e m
  exact (Fast.signTriesWith_eq limit cached height bound sk e m).symm

@[csimp] theorem randomizerTries_csimp : @randomizerTries = @Fast.randomizerTries := by
  funext P root e m base limit start
  exact (Fast.randomizerTries_eq P root e m base limit start).symm

@[csimp] theorem verify_csimp : @verify = @Fast.verify := by
  funext pk e m sig
  exact (Fast.verify_eq pk e m sig).symm

end leanXMSS.Spec.Ref.F1600
