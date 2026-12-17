module

public import Proof.Rpm.Keys
public import Proof.Transfer.OneUser
public import Proof.MultiUser.Main

@[expose] public section

/-!
# leanXMSS: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`) in the random permutation model, with up to `maxUsers` users:
the game counts the work of a run by kind, a counting mode says which kinds are charged to the
adversary, and `maxSignings` caps the signing requests for the user of the forgery.

A key is pruned to the leaf indices below `2^b`, `b ≤ 32` (`Spec.scheme b`); `b = 32` is the whole
tree.

The first two theorems are for one user, in the mode `{direct, verifier}`: the adversary's own calls
of `π` and `π⁻¹` and the calls of `π` of the final verification are charged; key generation and the
signer are not. The first is for the whole tree, the second for every pruning.

The third is for up to `2^40` users and every pruning, in the mode `{direct, sign, verifier}`, which
charges the adversary's own calls, its signing requests (one unit each) and the final verification.

Obligation: the scheme is stateful, so the application must never sign at one leaf index of a key twice. -/

namespace leanXMSS

open Model

/-- In the random permutation model, leanXMSS with the whole tree (`b = 32`) has 159 bits of
security for one user in the counting mode `{direct, verifier}`: for every adversary and every
`q ≥ 1`, the probability that the adversary forges with at most `2^32` signing requests, never two
at one leaf index, and with at most `q` calls of `π` and `π⁻¹`, its own and those of the final
verification, is at most `q · 2^-159`. -/
theorem unforgeability :
    StronglyUnforgeable (Spec.scheme 32)
      (maxUsers := 1)
      (maxSignings := 2 ^ 32)
      (countingMode := {.direct, .verifier})
      (securityBits := 159) :=
  Transfer.stronglyUnforgeable_one _ Rpm.spec_stronglyUnforgeable_159

/-- In the random permutation model, leanXMSS with keys pruned to the leaf indices below `2^b` has
158 bits of security for one user in the counting mode `{direct, verifier}`: for every adversary
and every `q ≥ 1`, the probability that the adversary forges with at most `2^32` signing requests,
never two at one leaf index, and with at most `q` calls of `π` and `π⁻¹`, its own and those of the
final verification, is at most `q · 2^-158`. -/
theorem unforgeabilityPruned (b : Fin 33) :
    StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1)
      (maxSignings := 2 ^ 32)
      (countingMode := {.direct, .verifier})
      (securityBits := 158) :=
  MultiUser.stronglyUnforgeable_one158 b

/-- In the random permutation model, leanXMSS with keys pruned to the leaf indices below `2^b` has
158 bits of security for up to `2^40` users in the counting mode `{direct, sign, verifier}`: for
every number of users up to the bound, every adversary and every `q ≥ 1`, the probability that the
adversary forges for a user to which it made at most `2^32` signing requests, never two at one leaf
index, with its own calls of `π` and `π⁻¹`, its signing requests (for all users) and the calls of
`π` of the final verification at most `q` in all, is at most `q · 2^-158`. -/
theorem multiUserUnforgeabilitySignMode (b : Fin 33) :
    StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 2 ^ 40)
      (maxSignings := 2 ^ 32)
      (countingMode := {.direct, .sign, .verifier})
      (securityBits := 158) :=
  MultiUser.stronglyUnforgeable_users40 b _

end leanXMSS
