module

public import Proof.Signing.Transfer
public import Proof.Signing.Numbers

@[expose] public section

/-!
# Signing is fast

After key generation from a uniform seed, the signer of `Scheme/Spec.lean` returns a signature within
`signFixed + 12,971,541 = 13,286,128` calls of `π`, except with probability `2^-144` over the seed and
the random permutation: its search makes at most `12,971,541` attempts except with probability
`rho ^ 12,971,541 + Q² / 2^509` (`Gen.tries_le`), which the numbers bound (`Gen.rho_pow_add_le`), and
each attempt is one call (`signsWithin_of_tries`).
-/

open ENNReal

namespace leanXmss.Spec

open Model

/-- **Signing is fast**: for every leaf index and message, after key generation from a uniform seed,
the signer returns a signature within 13,286,128 calls of `π` (314,587 outside its search and
12,971,541 attempts), except with probability `2^-144` over the seed and the random permutation. -/
theorem signingFast : SignsWithin scheme 13_286_128 ((2 : ℝ≥0∞)⁻¹ ^ 144) := by
  have h := signsWithin_of_tries Gen.triesBound ((2 : ℝ≥0∞)⁻¹ ^ 144) fun index message ↦
    (Gen.tries_le Gen.triesBound (by decide) index message).trans
      (Gen.rho_pow_add_le (by rw [keygenCalls_eq, signCalls_eq]))
  rwa [signFixed_eq, show 314_587 + Gen.triesBound = 13_286_128 from rfl] at h

end leanXmss.Spec
