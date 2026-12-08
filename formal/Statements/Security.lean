module

public import Proof.Public.Bound

@[expose] public section

/-!
# leanXMSS: the security theorem

The scheme (`Scheme/Spec.lean`): 18-byte hash values, one tree of height 32 over `2^32` WOTS+C keys
of 72 chains of length 4 and target sum 147, Keccak-256 truncated to 18 bytes.

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 is the sponge over `π`, and
the scheme runs over `π`.

The statement (`Model/SufCma.lean`): the adversary chooses the leaf index of every signing request,
and a run that requests one leaf index twice is a loss. The game counts the work of a run by kind,
and a counting mode says which kinds are charged to the adversary. The theorem is in the mode
`{direct, verifier}`: the adversary's own calls of `π` and `π⁻¹` and the calls of `π` of the final
verification are charged; key generation and the signer are not. An adversary whose charged work is
at most `q ≥ 1`, with probability one, forges with probability at most `q · 2^-142`. The same bound
holds in every mode that charges more kinds (`StronglyUnforgeable.mono_mode`).

Obligation: the scheme is stateful, so the application must never sign at one leaf index twice.

Not covered: several keys, pruned keys (a range of leaf indices, the subtrees outside it replaced by
surrogates); quantum adversaries; messages of other than 32 bytes; a signer other than the
deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between this
model and an implementation.
-/

namespace leanXmss

open Model

/-- leanXMSS has 142 bits of security in the mode `{direct, verifier}`: an adversary that chooses the
leaf index of each signing request, never twice the same, and whose calls of `π` and `π⁻¹`, with the
calls of `π` of the final verification, are at most `q`, forges with probability at most
`q · 2^-142`. Key generation and the signer are not charged to `q`. -/
theorem security : StronglyUnforgeable Spec.scheme {.direct, .verifier} 142 :=
  Public.spec_stronglyUnforgeable_of_slack 142 2 rfl (by norm_num)
    (by rw [Security.ownModelSlack_eq]; norm_num)

end leanXmss
