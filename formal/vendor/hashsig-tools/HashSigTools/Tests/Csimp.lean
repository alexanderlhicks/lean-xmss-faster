import HashSigTools.Fast.Csimp
import HashSigTools.Runner.CompiledCalls

/-!
Code compiled after importing `HashSigTools.Fast.Csimp` calls the packed permutation in place
of the readable one. Code compiled before keeps the readable permutation.
-/

open HashSigTools HashSigTools.Runner

def probePermutation (s : KeccakState) : KeccakState := Keccak.keccakF1600 s
def probeKeccak (data : List UInt8) : Keccak.Digest256 := Keccak.keccak256 data
def probeShake (data : List UInt8) : Vector UInt8 64 := Keccak.shake256 data 64

run_cmd CompiledCalls.check ``probePermutation [``FastKeccak.permute] [``Keccak.keccakF1600, ``Keccak.round]
run_cmd CompiledCalls.check ``probeKeccak [``FastKeccak.keccak256Short, ``FastKeccak.permute] [``Keccak.keccak256, ``Keccak.keccakF1600, ``Keccak.round]
run_cmd CompiledCalls.check ``probeShake [``FastKeccak.shake256, ``FastKeccak.permute] [``Keccak.shake256, ``Keccak.keccakF1600, ``Keccak.round]

-- Compiled in `HashSigTools.Reference`, before the substitution.
run_cmd CompiledCalls.check ``Keccak.keccak256 [``Keccak.round] [``FastKeccak.permute]
run_cmd CompiledCalls.check ``Keccak.shake256 [``Keccak.round] [``FastKeccak.permute]
