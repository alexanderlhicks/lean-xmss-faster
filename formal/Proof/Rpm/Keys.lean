module

public import Proof.Rpm.Security
public import Proof.Rpm.Bridge

@[expose] public section

/-!
# The proofs' bound in units of `2^-144`

The security proof bounds the proofs' game by `rpmBound q`
(`leanXmss.Security.leanXmss_rpm_security`): the model's `(2q + ownModelSlack) · 2^-144`, two
seed-elimination terms of at most the game's hash calls over `2^256` each, and the sponge term
`Q² / 2^509` of the game's permutation calls `Q`. Both call counts are at most `q + 2^100`, so below
`2^143` calls the last three terms are at most `(q + 1) · 2^-144` (`rpmBound_le`), and the bound is
`(3q + ownModelSlack + 1) · 2^-144`: security of `Spec.scheme` at `bits` bits whenever
`ownModelSlack + 1 ≤ 120 · 2^(144 - bits)` (`spec_stronglyUnforgeable_of_slack`).
-/

open ENNReal

namespace leanXmss.Rpm

open Model Transfer Generic Security Generic.Cost Generic.Cost.KeyGenerationAndSigning
  Generic.Cost.Verification

/-- A count over `2^k`, in units of `2^-N`. -/
theorem div_two_pow_eq (n k N : ℕ) (hk : k ≤ N) :
    (n : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) =
      ((n * 2 ^ (N - k) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, show k + j - k = j by omega,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
  congr 1
  rw [mul_comm ((2 : ℝ≥0∞)⁻¹ ^ k), ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]

/-- The game's permutation calls, a request per leaf index: at most `q + 2^100`. -/
theorem permutationCalls_le (q : ℕ) :
    keygenCost + (q + signCost * Generic.lifetime) + verifyCost ≤ q + 2 ^ 100 := by
  have : keygenCost + signCost * Generic.lifetime + verifyCost ≤ 2 ^ 100 := by
    simp only [keygenCost, signCost, verifyCost, otsLeafCost, otsSignCost, openCost,
      otsSecretsCost, oneTimePublicKeyCost, treeNodeCost, treePathCost, thCost, chainCount,
      logLifetime, Generic.lifetime, randomizerAttemptLimit]
    norm_num
  omega

/-- The real game's hash calls: at most `q + 2^100`. -/
theorem realGameCalls_le (q : ℕ) : Bridge.realGameCalls q ≤ q + 2 ^ 100 := by
  have : Bridge.keygenQueries + Generic.lifetime * Bridge.realSignCalls + Bridge.realVerifyCalls ≤
      2 ^ 100 := by
    simp only [Bridge.keygenQueries, Bridge.realSignCalls, Bridge.realVerifyCalls,
      Bridge.nodeQueries, Generic.lifetime, logLifetime]
    norm_num
  unfold Bridge.realGameCalls
  omega

set_option exponentiation.threshold 600 in
/-- **The proofs' bound below `2^143` calls**: at most `(3q + ownModelSlack + 1) · 2^-144`. -/
theorem rpmBound_le (q : ℕ) (hq : q < 2 ^ 143) :
    rpmBound q ≤ ((3 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  set Q := keygenCost + (q + signCost * Generic.lifetime) + verifyCost with hQdef
  set A := Bridge.realGameCalls q - Bridge.keygenQueries
  set B := Bridge.realGameCalls q - 1
  have hA : A ≤ q + 2 ^ 100 := (Nat.sub_le _ _).trans (realGameCalls_le q)
  have hB : B ≤ q + 2 ^ 100 := (Nat.sub_le _ _).trans (realGameCalls_le q)
  have hQ : Q ≤ q + 2 ^ 100 := permutationCalls_le q
  have hnat : (2 * q + ownModelSlack) * 2 ^ 365 + A * 2 ^ 253 + B * 2 ^ 253 + Q ^ 2 ≤
      (3 * q + (ownModelSlack + 1)) * 2 ^ 365 := by
    have hQ2 : Q ^ 2 ≤ (q + 2 ^ 100) ^ 2 := Nat.pow_le_pow_left hQ 2
    have hqq : q * q ≤ 2 ^ 143 * q := Nat.mul_le_mul_right q hq.le
    have hexp : (q + 2 ^ 100) ^ 2 = q * q + 2 ^ 101 * q + 2 ^ 200 := by ring
    have hA' := Nat.mul_le_mul_right (2 ^ 253) hA
    have hB' := Nat.mul_le_mul_right (2 ^ 253) hB
    rw [hexp] at hQ2
    clear_value Q A B
    linarith
  have hsq : ((Q : ℝ≥0∞)) ^ 2 / 2 ^ 509 = ((Q ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_pow]
  have hrhs : ((3 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 =
      (((3 * q + (ownModelSlack + 1)) * 2 ^ (509 - 144) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [← div_two_pow_eq _ 144 509 (by norm_num), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow]
  unfold rpmBound Bridge.romAdversaryBound
  rw [← hQdef, hsq, hrhs, div_two_pow_eq _ 144 509 (by norm_num),
    div_two_pow_eq _ 256 509 (by norm_num), div_two_pow_eq _ 256 509 (by norm_num), ← add_mul,
    ← add_mul, ← add_mul]
  gcongr
  simp only [← Nat.cast_add]
  exact_mod_cast (by simpa using hnat)

/-- **Security of `Spec.scheme`** at `bits = 144 - k` bits, when `ownModelSlack + 1 ≤ 120 · 2^k`:
the proofs' bound (`leanXmss_rpm_security`) through `rpmBound_le`, the byte encoding
(`Spec.encoding`) and the 120 calls of an accepting verification. -/
theorem spec_stronglyUnforgeable_of_slack (bits k : ℕ) (hk : bits + k = 144) (h3 : 3 ≤ 2 ^ k)
    (hc : ownModelSlack + 1 ≤ 120 * 2 ^ k) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at h3
  refine stronglyUnforgeable_of_scaled leanXmss_rpm_security le_rfl (fun q hq ↦ ?_) h3 hc
  rw [hk]
  exact rpmBound_le q (hq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

end leanXmss.Rpm

end
