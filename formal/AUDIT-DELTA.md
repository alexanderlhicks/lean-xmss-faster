# What the audit of `8bb05c9` covers in this tree

The leanXMSS audit reviewed commit `8bb05c9`, which covers the headline theorems (`Statements/`), the model
(`Model/`) and the scheme (`Scheme/`), with the proofs checked by Lean's kernel. This tree has since
reorganized the scheme into one readable reference and added a fast implementation. This note lists
every change to the reviewed folders and the check that covers it. A reader of the audit can use it to
tell what still holds without reviewing the whole tree again.

## Summary

The audited theorems are about `Spec.scheme`. In this tree, `Spec.scheme` keeps the same seed sampler.
Its key generation, signing and verification are proved equal to the audited definitions, query by
query (`Audit/Migration.lean`). The audited definitions are kept word for word in `Audit/Pin8bb05c9/`.
`scripts/check_audit_copy.py` checks them against the pin's git blob IDs.

`StatementsCheck.lean` pins the following by value:

- the theorem statements;
- these equalities;
- every parameter, domain string and address type;
- the SHAKE256 read lengths;
- the secret-key layout.

The kernel checks all the proofs again in every build, and `AxiomsCheck.lean` checks their axioms. So the
audit's reading of what the headline theorems say carries over to this tree unchanged. The audit's
assurance about the proofs carries over insofar as it rests on the kernel check, which every build
repeats.

## Changes to the reviewed folders

| Reviewed file at `8bb05c9` | In this tree | Checked by |
| --- | --- | --- |
| `Statements/Security.lean`, `Correctness.lean`, `Costs.lean`, `RandomPermutationModel.lean` | unchanged | `git diff 8bb05c9 -- formal/Statements` shows only the new `Implementation.lean` |
| `StatementsCheck.lean` | the audited text plus new sections: implementation theorems, the audit equalities, values of the parameters, encodings and key layout. The one changed line is the `#print` of `Model.KeccakState`, now an abbreviation | `example : leanXMSS.Model.KeccakState = Vector UInt64 25 := rfl` next to it |
| `Model/RandomPermutationModel.lean` | `KeccakState` is an abbreviation of `leanXMSS.KeccakState`, the same type `Vector UInt64 25` | the same `example` |
| Other `Model/` files | unchanged | `git diff 8bb05c9 -- formal/Model` |
| `Scheme/Keccak.lean`, `Scheme/Shake.lean` | moved to `Scheme/Core/`, which imports only Lean's `Init`. SHAKE256 now flattens the squeezed blocks once (`readPrefix`) instead of once per byte | `Audit/Migration.lean`: `Keccak.keccak256With_eq` and `Keccak.shake256With_eq` (via `readPrefix_eq`) |
| `Scheme/Spec.lean` | the algorithms are in `Scheme/Core/Reference.lean`, written over any monad and any two hashes. `Scheme/Spec.lean` instantiates them with the permutation oracle | `Audit/Migration.lean`: `Spec.keygen_eq`, `Spec.sign_eq` (through `randomizer_eq` and `path_eq`), `Spec.verify_eq`, pinned in `StatementsCheck.lean` |
| Parameters, `TAG`, `CONTEXT`, `FRAME`, address types, `adrs`, `SecretKey` | moved to `Scheme/Core/Reference.lean` | pinned by value or by `#print` in `StatementsCheck.lean` |
| `xofBytes`, `XofRead` (in `Proof/Generic/HashSignatures.lean`) | moved to `Scheme/Core/Reference.lean`, so that the reference states its own read lengths | pinned by value (`1296`, `50`) and by `#print` in `StatementsCheck.lean` |

`Proof/` changed where it referred to moved definitions, and it gained the bridges to the fast
implementation. In `Proof/Signing/Generic.lean`, the audited equalities between the specification and
the generic combinators of `HashSignatures.lean` now go through the reference. Every build checks `Proof/`
with the kernel, and `AxiomsCheck.lean` checks its axioms.

## The transition commits, and what this tree adds

Commit `2900b60` moved the algorithms into the reference and removed the audited `Scheme/Spec.lean`
definitions in the same step. It re-proved the generic equalities in `Proof/Signing/Generic.lean`
(`keygen_eq`, `path_eq`, `signTries_eq`, `verify_eq`, `sign_eq`) against the new specification. These
relate the specification to the proof's own combinators, not to the audited text.

The moved constants were not pinned until `3bc59ef`, so nothing showed that the new reference computes
what the audited one computed. That pin pass fixed the values. This tree closes the remaining gap with a
durable check rather than a transition commit:

- the audited text is kept in `Audit/Pin8bb05c9/`, which nothing else imports;
- `Audit/Migration.lean` proves key generation, signing and verification equal to it.

The check stays in the build. A later edit to the reference that changes what it computes fails the
build.

## What a reader of the audit should read anew

1. `Statements/Implementation.lean`. These are new claims, not covered by the audit:
   - the fast runners agree with the specification on every input;
   - the specification only makes forward queries to the permutation;
   - bounded signing agrees with the specification.
2. The executable trust boundary. The theorems are about Lean definitions. The runners execute their
   compiled code, so they also trust Lean's compiler and runtime. The shared import policy
   (`vendor/hashsig-tools/HashSigTools/Runner/ImportPolicy.lean`) and the two
   import checks ensure that neither runner links an `@[extern]` or `@[implemented_by]` override, and that
   the reference runner links no `@[csimp]` substitution.
3. `Audit/Pin8bb05c9/` against `8bb05c9`, checked with `scripts/check_audit_copy.py` or with `git diff`
   after undoing the namespace. Also the statements of `Audit/Migration.lean` in `StatementsCheck.lean`.
4. Optionally, `Scheme/Core/Reference.lean`, the readable reference. The equalities above make reading it
   unnecessary for the audit's conclusions.

## Re-checking

```sh
cd formal
lake build                              # every proof, StatementsCheck, AxiomsCheck, Tests
python3 scripts/check_audit_copy.py     # Audit/Pin8bb05c9/ is the audited text
git diff 8bb05c9 -- Statements Model StatementsCheck.lean
```

Still open: independent kernel replays (nanoda, and other external checkers) of the audit pin and of
this tree. A replay of leanSPHINCS needed over 80 GB on a 94 GB shared host, so these runs need a larger
or idle machine.
