module

public import Proof.Security.OwnFirstLane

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

/-- The model's constant: the verification's calls in each lane and lane 1's forgery probes. -/
def ownModelSlack : Nat := 2 * verifyHashCalls + CappedChain.forgeryProbeCount

theorem ownModelSlack_eq : ownModelSlack = 278 := by
  rw [ownModelSlack, verifyHashCalls_eq]
  simp [CappedChain.forgeryProbeCount, numChains]

/-- **The model at the adversary's own count**: `(2q + 278) / 2^144`. -/
theorem concreteScheme_security (q : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q) :
    forgeAdvantage Concrete.scheme adversary ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
  by_cases hq : q < 2 ^ 143
  · refine (capped_forgeAdvantage_le_exactFirstLane_add_secondLane adversary).trans ?_
    refine (add_le_add (CappedChain.exactFirstLane_probability_le q adversary hown)
      (hasSecondLaneBound q adversary hown hq)).trans ?_
    rw [← ENNReal.add_div, show digestBits = 144 from rfl]
    refine ENNReal.div_le_div ?_ le_rfl
    exact_mod_cast (show q + verifyHashCalls + CappedChain.forgeryProbeCount + (q + verifyHashCalls) ≤
      2 * q + ownModelSlack by simp only [ownModelSlack]; omega)
  · calc forgeAdvantage Concrete.scheme adversary ≤ 1 := prEvent_le_one _
      _ = ((2 ^ 144 : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) :=
        (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm
      _ ≤ _ := ENNReal.div_le_div (by exact_mod_cast (show 2 ^ 144 ≤ 2 * q + ownModelSlack by omega))
        le_rfl

end leanXmss.Security
end

end
