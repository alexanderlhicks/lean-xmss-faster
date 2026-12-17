# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of leanXMSS. |
| [`Model/`](Model) | The random permutation model, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | The specification of leanXMSS, and the specs of Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `unforgeability` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random permutation
  model, at 159 bits, for one user. The adversary chooses the leaf index of each signing request; a forgery for a
  user to which it requested one leaf index twice does not win. See below for nuances on the bit-security notion.
- `multiUserUnforgeabilitySignMode` (`Statements/Security.lean`): strong unforgeability for the multi-user setting,
  at 158 bits for up to `2^40` users (see below).
- `correctness` (`Statements/Correctness.lean`): for a seed, a leaf index and a message, the signer returns a valid
  signature, except with negligible probability.

### Performance

- `fixedCosts` (`Statements/Costs.lean`): worst-case costs of key generation and of verification.
- `signingCost` (`Statements/Costs.lean`): worst-case cost of signing a message at a leaf index that an adversary
  chooses, except with negligible probability.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorem uses their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the random
permutation oracle (`π` and `π⁻¹`), and also the 126 calls to `π` that are needed to verify the forgery (see
`QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 126) / 2^159`.

## The multi-user theorem

`Model/SufCma.lean` defines strong unforgeability with several users, without corruption: each user has a key from
its own seed, the adversary gets every public key, may ask for signatures under the key of any user at leaf indices
of its choice, and wins with a new signature for any user for which it never requested one leaf index twice. The
signing requests for the other users are not restricted. `maxSignings` caps the signing requests for the user of the
forgery (`signTarget`); a key has `2^32` leaf indices, so the cap `2^32` of the theorems is no further restriction.
With `numUsers = 1` this is the one-user notion.

`multiUserUnforgeabilitySignMode` counts the adversary's signing requests, for all users, in addition to its calls of
`π` and `π⁻¹` and the verification of the forgery (mode `{direct, sign, verifier}`). With one user, the honest
signer's calls of `π` are bounded by the `2^32` leaf indices; with several users the adversary can ask any user other
than the target for signatures, and the proof's step from the permutation to random oracles loses `Q² / 2^509`, `Q`
the calls of `π` of all parties. Counting the signing requests keeps that term bounded.

The theorem gives 158 bits, one less than for one user, for any number of users up to `2^40`: the leading term of the
bound, `2 · q / 2^160`, does not depend on the number of users, and the terms that do (two users with equal public
parameters, guessing one of the users' seeds, the step to random oracles) stay below `2^-159 · q` up to `2^40` users.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXMSS.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/` (`Tests/Spec.lean` signs once with
the interpreted Keccak-f: about 7 minutes).

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
