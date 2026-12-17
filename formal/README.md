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

A key may be pruned to the leaf indices below `2^b`, for `b ≤ 32` (`Spec.scheme b`; `b = 32` is the whole tree): it
generates the `2^b` one-time keys of those leaf indices and the tree above them, and at each level `z` from `b` up
replaces the subtree beside them (node `1` of level `z`) by a surrogate, `SHAKE256(P ‖ A(8, 0, z, 1) ‖ S)` read to 20
bytes. Its derivation of `P` binds its last leaf index `2^b − 1`, and its signer refuses the leaf indices from `2^b` up.
The verifier is the same for every `b`.

- `unforgeability` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random permutation
  model, at 159 bits, for one user, for keys pruned at any `b`. The adversary chooses the leaf index of each signing
  request; a forgery for a user to which it requested one leaf index twice does not win. See below for nuances on the
  bit-security notion.
- `multiUserUnforgeabilitySignMode` (`Statements/Security.lean`): strong unforgeability for the multi-user setting,
  at 158 bits for up to `2^40` users, for keys pruned at any `b` (see below).
- `correctness` (`Statements/Correctness.lean`): for every `b`, a seed, a leaf index below `2^b` and a message, the
  signer returns a valid signature, except with negligible probability.

### Performance

- `fixedCosts` (`Statements/Costs.lean`): worst-case costs of key generation (`266 · 2^b + 2 · (32 − b)` calls of
  `π`) and of verification (126).
- `signingCost` (`Statements/Costs.lean`): worst-case cost of signing a message at a leaf index that an adversary
  chooses, except with negligible probability, for every `b`.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Security model

The security model is leanSPHINCS's: the game with several users, the definition of bits of security and the
multi-user theorems are explained in its
[`SECURITYMODEL.md`](https://github.com/ethereum/lean-sphincs/blob/34833cf9c75a5b9c8ee385e7a776ac05d3387583/formal/SECURITYMODEL.md). For leanXMSS:

- the signing oracle also takes a leaf index, and the adversary wins only for a user for which it never requested
  one leaf index twice; a key has `2^b ≤ 2^32` leaf indices, so the cap `maxSignings = 2^32` does not restrict it
  further;
- a verification makes 126 calls of `π`, so in the mode `{q_H}` the one-user bound becomes `(q + 126) / 2^159`;

### Users with different prunings

If every user picks their own pruning `b`, the users of each pruning are covered by the theorems for that `b`, and users of
`m` different prunings sharing the permutation by the argument of
[Why one profile suffices](https://github.com/ethereum/lean-sphincs/blob/34833cf9c75a5b9c8ee385e7a776ac05d3387583/formal/SECURITYMODEL.md#why-one-profile-suffices):
one reduction per pruning, adding their advantages. This gives `158 − ⌈log₂ m⌉` bits for up to `2^40` users of each
pruning: 157 bits for two prunings, and with free choice of `b` (all 33 prunings) the worst case is 152 bits.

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
