module

public import Proof.Signing.Transfer
public import Proof.Signing.Numbers

@[expose] public section

/-!
# Signing at a leaf index and a message an adversary chooses

The signer of `Scheme/Spec.lean` returns a signature within `signFixed + 12,971,541 = 13,214,386`
calls of `π` at a leaf index and for a message an adversary chooses, after its own `q` calls of `π`
and `π⁻¹` and signatures at other leaf indices, except with probability `(q + 1) · 2^-144`: its
search makes at most `12,971,541` attempts except with probability
`(q + 1) · rho ^ 12,971,541 + Q² / 2^509` (`Gen.signsWithin_adaptive`), which the numbers bound
below `2^144` calls of the adversary (`Gen.adaptive_bound_le`); from `2^144` calls on, the bound is
at least one.
-/

open ENNReal

namespace leanXMSS.Spec

open Model

/-- **Signing at an adversary's leaf index and message**: the signer returns a signature within
13,214,386 calls of `π` (242,845 outside its search and 12,971,541 attempts), except with
probability `(q + 1) · 2^-144` for an adversary of `q` calls of `π` and `π⁻¹`. -/
theorem signingCost :
    SignsWithin scheme 13_214_386 fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  intro q A hA
  by_cases hq : q < 2 ^ 144
  · have h := Gen.signsWithin_adaptive (X := Gen.triesBound) (by decide) q A hA
    rw [signFixed_eq, show 242_845 + Gen.triesBound = 13_214_386 from rfl] at h
    exact h.trans (Gen.adaptive_bound_le hq)
  · refine (prEvent_le_one _).trans ?_
    calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 144 * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow]
      _ ≤ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
          gcongr
          exact_mod_cast (show 2 ^ 144 ≤ q + 1 by omega)

end leanXMSS.Spec
