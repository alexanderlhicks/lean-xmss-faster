module

public import Proof.Own.FirstLane

section

@[expose] public section

/-!
# The model at the adversary's own count

Both lanes charge the adversary's own hash calls once each, the verification's and lane 1's probes:
the model's forgery probability is at most two units per own call plus a constant, over `2^144`. No
bound on the whole game's calls is needed: the signer's calls are never charged.
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Security

/-- The model's constant: lane 1's charge on the verification (`CappedChain.verifierHazardCalls`)
and its forgery probes, and lane 2's charge on the verification (`verifyHashCalls`). -/
def ownModelSlack : Nat :=
  CappedChain.verifierHazardCalls + CappedChain.forgeryProbeCount + verifyHashCalls

theorem ownModelSlack_eq : ownModelSlack = 223 := by
  rw [ownModelSlack, verifyHashCalls_eq, CappedChain.verifierHazardCalls_eq]
  simp [CappedChain.forgeryProbeCount, targetSum, chainLength, winternitzBits]

/-- **The model at the adversary's own count**: `(2q + 223) / 2^144`. -/
theorem concreteScheme_security (q : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q) :
    forgeAdvantage Concrete.scheme adversary ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
  by_cases hq : q < 2 ^ 143
  · refine (capped_forgeAdvantage_le_exactFirstLane_add_secondLane adversary).trans ?_
    refine (add_le_add (CappedChain.exactFirstLane_probability_le q adversary hown)
      (hasSecondLaneBound q adversary hown hq)).trans ?_
    rw [← ENNReal.add_div, show digestBits = 144 from rfl]
    refine ENNReal.div_le_div ?_ le_rfl
    exact_mod_cast (show q + CappedChain.verifierHazardCalls + CappedChain.forgeryProbeCount +
        (q + verifyHashCalls) ≤
      2 * q + ownModelSlack by simp only [ownModelSlack]; omega)
  · calc forgeAdvantage Concrete.scheme adversary ≤ 1 := prEvent_le_one _
      _ = ((2 ^ 144 : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) :=
        (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm
      _ ≤ _ := ENNReal.div_le_div (by exact_mod_cast (show 2 ^ 144 ≤ 2 * q + ownModelSlack by omega))
        le_rfl

end leanXmss.Security
end

end
