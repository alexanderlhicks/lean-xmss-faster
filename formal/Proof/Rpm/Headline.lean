module

public import Proof.Transfer.VerifierMode
public import Proof.Generic.RpmScheme
public import Proof.Spec.Costs

@[expose] public section

/-!
# The security statement, assembled

The proofs' bound on the game of `sufCmaScheme` (adversaries with at most `q` calls of their own on
every path and at most `N ≥ 2^32` signing requests), at most `(q + slack) · 2^-bits` below `2^bits`
calls, gives security on every path for `xmssScheme` (`Proof/Transfer/StatementGame.lean`), carried to
`Spec.scheme` by an encoding (`Proof/Spec/Transport.lean`), and an accepting verification of
`Spec.scheme` makes 120 calls of `π` (`Spec.verify_accept_calls`), so a slack of at most 120 gives
security in the mode `{direct, verifier}` (`Proof/Transfer/VerifierMode.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Rpm

open Model Transfer Generic

/-- An accepting verification of `Spec.scheme` makes at least 120 calls of `π`. -/
theorem spec_acceptCost : AcceptCost Spec.scheme 120 :=
  fun σ pk message signature ↦ Spec.verify_accept_calls (permutationImpl σ) pk message signature

/-- **Security of `Spec.scheme`**, from the proofs' bound on `sufCmaScheme` for at most `N ≥ 2^32`
signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls with `slack ≤ 120`, and an
encoding of `xmssScheme` as `Spec.scheme`. -/
theorem stronglyUnforgeable_spec {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (e : Encoding xmssScheme Spec.scheme) (hslack : slack ≤ 120) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_directVerifier
    (e.stronglyUnforgeableOnPaths
      (stronglyUnforgeableOnPaths_of_advantageAtMost xmssScheme (advantageAtMost_xmssScheme h)
        (by rw [Fintype.card_fin]; exact hN) hbound))
    spec_acceptCost hslack

/-- **Security of `Spec.scheme`** from a bound `(a·q + c) · 2^-(bits + k)` below `2^bits` calls,
with `a ≤ 2^k` and `c ≤ 120 · 2^k`: for the bound `(2q + c) · 2^-144`, 142 bits when `c ≤ 480`
(`a = 2`, `k = 2`), 143 bits when `c ≤ 240` (`k = 1`). -/
theorem stronglyUnforgeable_spec_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 120 * 2 ^ k)
    (e : Encoding xmssScheme Spec.scheme) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_spec h hN (fun q hq ↦ (hbound q hq).trans (scaled_bound_le ha hc q)) e le_rfl

end leanXmss.Rpm

end
