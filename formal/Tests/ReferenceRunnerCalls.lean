import Runner.Reference
import HashSigTools.Runner.CompiledCalls

/-! The reference runner executes the readable permutation and never the packed one, which its
import graph does not even contain. -/

open HashSigTools HashSigTools.Runner

run_cmd CompiledCalls.check ``main [``Keccak.round] [`FastKeccak.permute, `FastKeccak.wideRounds,
  `leanXMSS.Runner.Hex.decode, `leanXMSS.Fast.verifyBuffer]
