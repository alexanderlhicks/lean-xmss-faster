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

/-- Key generation, one signature and one verification make at most 1,318,554,959,873,
4,295,281,883 and 120 calls of `π`. -/
theorem costs : CostsAtMost Spec.scheme 1_318_554_959_873 4_295_281_883 120 :=
  Spec.costsAtMost

end leanXmss
