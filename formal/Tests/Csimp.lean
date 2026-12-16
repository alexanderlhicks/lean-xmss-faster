import Fast.Csimp
import HashSigTools.Runner.CompiledCalls

/-!
Code compiled after importing `Fast.Csimp` runs the fast implementation where it names the
reference at Keccak-f[1600]. `HashSigTools.Runner.CompiledCalls.check` follows the compiled IR.
-/

open leanXMSS leanXMSS.Spec HashSigTools HashSigTools.Runner

def probeRefVerify (pk : Bytes) (e : Nat) (m sig : Bytes) : Bool :=
  Ref.verify Keccak.keccakF1600 pk e m sig
def probeKeygenWith (count height cached : Nat) (S : Bytes) : Bytes × SecretKey :=
  Ref.F1600.keygenWith count height cached S
def probeSign (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes := Ref.F1600.sign sk e m
def probeSignTries (limit cached height bound : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) :
    Option Bytes × Nat :=
  Ref.F1600.signTriesWith limit cached height bound sk e m
def probeRandomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    Option (Bytes × List Nat) × Nat :=
  Ref.F1600.randomizerTries P root e m base limit start
def probeVerify (pk : Bytes) (e : Nat) (m sig : Bytes) : Bool := Ref.F1600.verify pk e m sig

run_cmd CompiledCalls.check ``probeRefVerify [``FastKeccak.permute] [``Keccak.round]
run_cmd CompiledCalls.check ``probeKeygenWith [``Fast.keygenWith, ``FastKeccak.wideRounds] [``Keccak.round]
run_cmd CompiledCalls.check ``probeSign [``Fast.sign, ``FastKeccak.permute] [``Keccak.round]
run_cmd CompiledCalls.check ``probeSignTries [``Fast.signTriesWith, ``FastKeccak.permute] [``Keccak.round]
run_cmd CompiledCalls.check ``probeRandomizerTries [``Fast.randomizerTries] [``Keccak.round]
run_cmd CompiledCalls.check ``probeVerify [``Fast.verify, ``FastKeccak.permute] [``Keccak.round]

/-! Each substitution, stated against the reference expression it replaces. -/

example : (fun data ↦ Ref.keccak Keccak.keccakF1600 data) = Fast.keccak := Ref.F1600.keccak_csimp
example : (fun data length ↦ Ref.shake Keccak.keccakF1600 data length) = Fast.shake :=
  Ref.F1600.shake_csimp
example : (fun count height cached S ↦ Ref.keygenWith Keccak.keccakF1600 count height cached S) =
    Fast.keygenWith :=
  Ref.F1600.keygenWith_csimp
example : (fun S ↦ Ref.keygen Keccak.keccakF1600 S) = Fast.keygen := Ref.F1600.keygen_csimp
example : (fun sk e m ↦ Ref.sign Keccak.keccakF1600 sk e m) = Fast.sign := Ref.F1600.sign_csimp
example : (fun limit cached height bound sk e m ↦
      Ref.signTriesWith Keccak.keccakF1600 limit cached height bound sk e m) = Fast.signTriesWith :=
  Ref.F1600.signTriesWith_csimp
example : (fun P root e m base limit start ↦
      Ref.randomizerTries Keccak.keccakF1600 P root e m base limit start) = Fast.randomizerTries :=
  Ref.F1600.randomizerTries_csimp
example : (fun pk e m sig ↦ Ref.verify Keccak.keccakF1600 pk e m sig) = Fast.verify :=
  Ref.F1600.verify_csimp
