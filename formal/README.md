# Lean proof

To review the result, read three folders. `Proof/` is everything else.

| Folder | Content |
|---|---|
| [`Model/`](Model) | The random permutation model, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | leanXMSS over the permutation, on bytes (`Spec.lean`), with Keccak-f and Keccak-256 (`Keccak.lean`). |
| [`Statements/`](Statements) | The theorems below, about the scheme of `Scheme/Spec.lean`. |

The security proof runs on another form of the scheme (`Proof/Scheme/`, structured values; ported from leanVM's
proof of leanXMSS and moved to the parameters here); `Proof/Spec/` proves that it is the scheme of
`Scheme/Spec.lean` under the byte encoding of keys, leaf indices, messages and signatures.

## Theorems

- `security` (`Statements/Security.lean`): strong unforgeability in the random permutation model, at 142 bits.
  The adversary chooses the leaf index of each signing request; a run that requests one leaf index twice is a
  loss (`Model/SufCma.lean`). The game counts the work of a run by kind: signing requests, the adversary's calls
  of the permutation, and the calls of key generation, of the signer and of the verification. A counting mode is
  the set of kinds charged to `q`. The theorem is in the mode that charges the adversary's calls and the final
  verification: an adversary whose calls of the permutation, with those of the verification of its forgery, are
  at most `q` forges with probability at most `q / 2^142`. Key generation and the signer are not charged. The
  same bound holds in every mode that charges more.
- `costs` (`Statements/Costs.lean`): key generation calls the permutation at most 1,318,554,959,873 times
  (`307 · 2^32 + 1`), one signature at most 4,295,281,883 times (the search run to its limit of `2^32`
  attempts), one verification at most 120 times.
- `signingFast` (`Statements/SigningCost.lean`): for a leaf index and a message fixed in advance, one signature
  after key generation is returned within 13,286,128 permutation calls, except with probability `2^-144`.
- `correctness` (`Statements/Correctness.lean`): for a seed, a leaf index and a message that an adversary
  chooses after `q` calls of the permutation, the signer returns a signature and the verifier accepts it, except
  with probability `(q + 2^41)² / 2^508`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXmss.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/` (`Tests/Spec.lean` signs once with
the interpreted Keccak-f: about 9 minutes).

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
