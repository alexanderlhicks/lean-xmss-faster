import Runner.Fast
import HashSigTools.Runner.CompiledCalls

/-! Check the signature buffer path and the packed permutations in the compiled fast runner. -/

open HashSigTools HashSigTools.Runner

run_cmd CompiledCalls.check ``main [``FastKeccak.permute, ``FastKeccak.wideRounds,
  ``leanXMSS.Runner.Hex.decode, ``leanXMSS.Fast.verifyBuffer,
  ``leanXMSS.Fast.verifyMany] [``Keccak.round, ``leanXMSS.Fast.verify]
