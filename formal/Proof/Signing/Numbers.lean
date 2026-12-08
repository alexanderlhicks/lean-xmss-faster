module

public import Proof.Signing.Codeword
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The number of attempts

`X = 12,971,541` attempts: the search rejects each with probability `1 - p`, `p = codeWords / 2^144`,
and `(1 - p)^X ≤ e^{-pX} ≤ 2^-144 / (1 + 1/200000)`, since `pX ≥ 144 · 0.6931471808 + 1/200000 >
144 log 2 + 1/200000`; the rest of `2^-144` holds the transfer's `Q² / 2^509`. (The least `X` with
`e^{-pX} ≤ 2^-144` is `12,971,541`; with `(1 - p)^X` itself, `12,971,491`.)
-/

open ENNReal

namespace leanXmss.Spec.Gen

/-- The attempts of the signing bound. -/
def triesBound : ℕ := 12_971_541

theorem real_bound :
    (1 - (codeWords : ℝ) / 2 ^ 144) ^ triesBound ≤ ((2 : ℝ) ^ 144)⁻¹ * (1 + 1 / 200000)⁻¹ := by
  set p : ℝ := (codeWords : ℝ) / 2 ^ 144 with hp
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hp1 : 0 ≤ 1 - p := by rw [hp]; norm_num [codeWords]
  have h2 : (1 - p) ^ triesBound ≤ Real.exp (triesBound * -p) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp1 h1 _
  have hlog := Real.log_two_lt_d9
  have h3 : (triesBound : ℝ) * -p ≤ -Real.log (2 ^ 144) + -(1 / 200000) := by
    have : (144 : ℝ) * 0.6931471808 + 1 / 200000 ≤ triesBound * p := by
      rw [hp]; norm_num [triesBound, codeWords]
    rw [Real.log_pow]
    push_cast
    linarith
  have h4 : Real.exp (-Real.log (2 ^ 144) + -(1 / 200000)) =
      ((2 : ℝ) ^ 144)⁻¹ * (Real.exp (1 / 200000))⁻¹ := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)]
  have h5 : (Real.exp (1 / 200000))⁻¹ ≤ (1 + 1 / 200000 : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / 200000 : ℝ)])
  calc (1 - p) ^ triesBound ≤ Real.exp (triesBound * -p) := h2
    _ ≤ Real.exp (-Real.log (2 ^ 144) + -(1 / 200000)) := Real.exp_le_exp.mpr h3
    _ = ((2 : ℝ) ^ 144)⁻¹ * (Real.exp (1 / 200000))⁻¹ := h4
    _ ≤ ((2 : ℝ) ^ 144)⁻¹ * (1 + 1 / 200000)⁻¹ := mul_le_mul_of_nonneg_left h5 (by positivity)

set_option exponentiation.threshold 600 in
/-- **The signing bound's numbers**: `rho ^ X` and the transfer's term for key generation and one
signature together are at most `2^-144`. -/
theorem rho_pow_add_le {Q : ℕ} (hQ : Q ≤ 1_318_554_959_873 + 4_295_281_883) :
    rho ^ triesBound + ((Q : ℝ≥0∞) ^ 2) / 2 ^ 509 ≤ (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  have hr : (1 - (codeWords : ℝ≥0∞) / 2 ^ 144) = ENNReal.ofReal (1 - (codeWords : ℝ) / 2 ^ 144) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have hpow : rho ^ triesBound ≤ ENNReal.ofReal (((2 : ℝ) ^ 144)⁻¹ * (1 + 1 / 200000)⁻¹) := by
    refine (pow_le_pow_left' rho_le _).trans ?_
    rw [hr, ← ENNReal.ofReal_pow (by norm_num [codeWords])]
    exact ENNReal.ofReal_le_ofReal real_bound
  have hQ' : ((Q : ℝ≥0∞) ^ 2) / 2 ^ 509 = ENNReal.ofReal ((Q : ℝ) ^ 2 / 2 ^ 509) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have htarget : (2 : ℝ≥0∞)⁻¹ ^ 144 = ENNReal.ofReal (((2 : ℝ) ^ 144)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  have hQr : (Q : ℝ) ≤ 1_318_554_959_873 + 4_295_281_883 := by exact_mod_cast hQ
  have hsum : ((2 : ℝ) ^ 144)⁻¹ * (1 + 1 / 200000)⁻¹ + (Q : ℝ) ^ 2 / 2 ^ 509 ≤
      ((2 : ℝ) ^ 144)⁻¹ := by
    have hsq : (Q : ℝ) ^ 2 ≤ (1_318_554_959_873 + 4_295_281_883) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQr 2
    have : (Q : ℝ) ^ 2 / 2 ^ 509 ≤ (1_318_554_959_873 + 4_295_281_883) ^ 2 / 2 ^ 509 :=
      div_le_div_of_nonneg_right hsq (by positivity)
    refine (add_le_add le_rfl this).trans ?_
    norm_num
  rw [hQ', htarget]
  refine (add_le_add hpow le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsum

end leanXmss.Spec.Gen
