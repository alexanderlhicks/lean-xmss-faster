module

public import Proof.Signing.Main
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanXMSS: the costs of the honest parties

Key generation and verification make a fixed number of calls of `π` (`fixedCosts`). Signing is
bounded at a leaf index and for a message chosen by an adversary that sees the public key, makes its
own calls of `π` and `π⁻¹` and asks for earlier signatures, never twice at one leaf index, except
with a probability linear in those calls (`signingCost`).

The signer of `Scheme/Spec.lean` searches for a randomizer whose digest is a codeword (its 72 digits
sum to 147, probability about `2^-17` per attempt), stopping after `2^32` attempts. Outside its
search a signature makes 242,845 calls, most of them rebuilding the `2^10` one-time keys under the
signed leaf.
-/

namespace leanXmss

open Model
open scoped ENNReal

/-- Key generation makes at most 1,017,907,249,152 calls of `π` and a verification at most 112. -/
theorem fixedCosts : CostsAtMost Spec.scheme 1_017_907_249_152 112 :=
  Spec.costsAtMost

/-- For a leaf index and a message an adversary chooses after at most `q` calls of `π` and `π⁻¹` and
signatures at other leaf indices, the signer returns a signature within 13,214,386 calls of `π`,
except with probability `(q + 1) · 2^-144`. -/
theorem signingCost :
    SignsWithin Spec.scheme (calls := 13_214_386)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) :=
  Spec.signingCost

end leanXmss
