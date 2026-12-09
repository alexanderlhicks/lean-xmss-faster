module

public import Proof.Signing.Main

@[expose] public section

/-!
# leanXMSS: signing is fast

The signer of `Scheme/Spec.lean` searches for a randomizer whose digest is a codeword (its 72 digits
sum to 147, probability about `2^-17` per attempt), stopping after `2^32` attempts. For every leaf
index and message, after key generation from a uniform seed, it returns a signature within the
number of calls of `π` below, except with probability `2^-144` over the seed and the random
permutation. Outside its search a signature makes 242,845 calls, most of them rebuilding the `2^10`
one-time keys under the signed leaf.
-/

namespace leanXmss

open Model
open scoped ENNReal

/-- leanXMSS signs within 13,214,386 calls of `π`, except with probability `2^-144`. -/
theorem signingFast : SignsWithin Spec.scheme 13_214_386 ((2 : ℝ≥0∞)⁻¹ ^ 144) :=
  Spec.signingFast

end leanXmss
