module

public import Proof.Seed.FiniteTable

section

@[expose] public section

/-!
# Guessing a uniform seed

`GuessBound hit` says each input names a uniform master seed with probability at most `2^-256`, as
`SeedHit`, a seed derivation's input carrying the seed, does (`probEvent_derivationSeedHit_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Security

abbrev SeedHit := DerivationSeedHit

/-- `hit input seed`, an input naming a seed, holds for at most one uniform seed in `2^256`. -/
def GuessBound (hit : HashInput → MasterSeed → Prop) : Prop :=
  ∀ input, Pr{let x ← sampleMasterSeed}[(hit input) x] ≤ 1 / ((2 ^ 256 : Nat) : ℝ≥0∞)

end leanXmss.Security
end

end
