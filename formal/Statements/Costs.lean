module

public import Proof.Spec.Costs

@[expose] public section

/-!
# leanXMSS: the costs of the honest parties

Worst-case calls of the permutation `π` for the scheme of `Scheme/Spec.lean`, with probability one
over the random permutation (`Model/Costs.lean`): key generation, one signature (the search to its
limit of `2^32` attempts; `Statements/SigningCost.lean` has the cost of a typical signature) and one
verification.
-/

namespace leanXmss

open Model

/-- Key generation, one signature and one verification make at most 1,017,907,249,152,
4,295,210,141 and 112 calls of `π`. -/
theorem costs : CostsAtMost Spec.scheme 1_017_907_249_152 4_295_210_141 112 :=
  Spec.costsAtMost

end leanXmss
