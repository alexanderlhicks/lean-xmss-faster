# Lean proof

To review the result, read three folders. `Proof/` is everything else.

| Folder | Content |
|---|---|
| [`Model/`](Model) | The random permutation model, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | leanXMSS over the permutation, on bytes (`Spec.lean`), with Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |
| [`Statements/`](Statements) | The theorems below, about the scheme of `Scheme/Spec.lean`. |

The proofs run on another form of the scheme (`Proof/Generic/`); `Proof/Spec/` proves that it is the scheme of
`Scheme/Spec.lean` under the byte encoding of keys, leaf indices, messages and signatures.

## Theorems

- `security` (`Statements/Security.lean`): strong unforgeability in the random permutation model, at 143 bits.
  The adversary chooses the leaf index of each signing request; a run that requests one leaf index twice is a
  loss (`Model/SufCma.lean`). The game counts the work of a run by kind: signing requests, the adversary's calls
  of the permutation, and the calls of key generation, of the signer and of the verification. A counting mode is
  the set of kinds charged to `q`. The theorem is in the mode that charges the adversary's calls and the final
  verification: an adversary whose calls of the permutation, with those of the verification of its forgery, are
  at most `q` forges with probability at most `q / 2^143`. Key generation and the signer are not charged. The
  same bound holds in every mode that charges more.
- `fixedCosts` (`Statements/Costs.lean`): key generation calls the permutation at most 1,017,907,249,152 times
  (`237 · 2^32`), one verification at most 112 times.
- `signingCost` (`Statements/Costs.lean`): for a leaf index and a message that an adversary chooses after seeing
  the public key, making `q` calls of the permutation and asking for signatures at other leaf indices (never
  twice at one), the signer returns a signature within 13,214,386 permutation calls, except with probability
  `(q + 1) · 2^-144`.
- `correctness` (`Statements/Correctness.lean`): for a seed, a leaf index and a message that an adversary
  chooses after `q` calls of the permutation, the signer returns a signature and the verifier accepts it, except
  with probability `(q + 2^41)² / 2^508`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXMSS.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/` (`Tests/Spec.lean` signs once with
the interpreted Keccak-f: about 8 minutes).

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
