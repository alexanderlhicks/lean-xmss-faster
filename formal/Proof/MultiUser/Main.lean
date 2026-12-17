module

public import Proof.MultiUser.Reduction.Bits

@[expose] public section

/-!
# Multi-user security of the scheme

`Core.muRomBound`: in the random-oracle experiment of `n` users of `schemeWithHash`, an adversary
that itself makes at most `q` hash calls on every path wins with probability at most
`forgeryBound n (q + 114)`, `114` the hash calls of a verification (`Reduction/Combine.lean`).

With the transfer from the random oracles to the permutation
(`stronglyUnforgeable_signMode_of_muRom_accept`) and the numbers of `Reduction/Bits.lean`, this gives
multi-user strong unforgeability of the scheme of `Scheme/Spec.lean`, for every pruning `b`, in the
counting mode `{direct, sign, verifier}`: 158 bits for up to `2^40` users, for every bound on the signing requests
for the user of the forgery (the transcript of a winning run requests at most one signature per
leaf index of that user). The leading term of `forgeryBound`, `2 · qH / 2^160`, does not depend on
the number of users, and the terms that do are below `2^-159 · q` up to `2^40` users.
-/

namespace leanXMSS.MultiUser

open Core

/-- **Multi-user strong unforgeability, `2^40` users: 158 bits**, for keys pruned to the leaf
indices below `2^b`. -/
theorem stronglyUnforgeable_users40 (b : Fin (Spec.H + 1)) (maxSignings : ℕ) :
    Model.StronglyUnforgeable (Spec.scheme b) (2 ^ 40) maxSignings {.direct, .sign, .verifier} 158 :=
  letI := Spec.pruning b
  stronglyUnforgeable_signMode_of_muRom_accept b
    (fun n q' => forgeryBound n (q' + 114))
    (fun n _ _ => muRomBound n)
    harith_users40

/-- **One user of a pruned key: 158 bits** in the counting mode `{direct, verifier}`, for at most
`2^32` signing requests, from the multi-user bound at one user (`forgeryBound 1 qH`, whose terms
in the number of users are `qH / 2^256` and nothing else). -/
theorem stronglyUnforgeable_one158 (b : Fin (Spec.H + 1)) :
    Model.StronglyUnforgeable (Spec.scheme b) 1 (2 ^ 32) {.direct, .verifier} 158 :=
  letI := Spec.pruning b
  stronglyUnforgeable_one_of_muRom_accept b
    (fun q' => forgeryBound 1 (q' + 114))
    (muRomBound 1)
    harith_one

end leanXMSS.MultiUser

end
