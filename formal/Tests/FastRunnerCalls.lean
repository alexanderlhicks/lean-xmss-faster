import Runner.Fast
import HashSigTools.Runner.CompiledCalls

/-! The fast runner executes the packed permutations and never the readable one. -/

open HashSigTools HashSigTools.Runner

run_cmd CompiledCalls.check ``main [``FastKeccak.permute, ``FastKeccak.wideRounds] [``Keccak.round]
