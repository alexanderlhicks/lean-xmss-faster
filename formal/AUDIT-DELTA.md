# What the audit pin `3b90ffe` covers in this tree

The upstream audit scope ([`audit/audit-scope.md`](../audit/audit-scope.md)) covers the 160-bit
leanXMSS at upstream commit `3b90ffe`: the headline theorems (`Statements/`), the model (`Model/`) and
the scheme (`Scheme/`), with the proofs checked by Lean's kernel. This tree moved the scheme's shared
definitions into a readable reference and added a fast implementation. This note lists every change to
the pinned folders and what checks each one, so a reader of the audit can tell what still holds without
reviewing the whole tree again.

An earlier audit reviewed the 143-bit scheme at `8bb05c9`. When this tree moved to the 160-bit
parameters, `3b90ffe` replaced that pin and the 143-bit copy was removed.

## Summary

The audited theorems are about `Spec.scheme`. In this tree `Scheme/Spec.lean` is upstream's file with
its prelude (parameters, domain strings, address types, `be`, `toNat`, `chunks`, `adrs` and
`SecretKey`) moved to `Scheme/Core/Reference.lean`, which the reference algorithms share. Its key
generation, signing and verification are proved equal to the pinned definitions, query by query
(`Audit/Migration.lean`). The pinned definitions are kept word for word in `Audit/Pin3b90ffe/`, and
`scripts/check_audit_copy.py` checks them against the pin's git blob IDs. `StatementsCheck.lean` pins
the theorem statements, these equalities, and every parameter, domain string, address type, read length
and the secret-key layout by value. The kernel checks all the proofs again in every build, and
`AxiomsCheck.lean` checks their axioms. So the audit's reading of what the headline theorems say carries
over to this tree unchanged. The audit's assurance about the proofs carries over to the extent that it
rests on the kernel check, which every build repeats.

## Changes to the pinned folders

| File at `3b90ffe` | In this tree | Checked by |
| --- | --- | --- |
| `Statements/` | unchanged | `git diff 3b90ffe -- formal/Statements` shows only the new `Implementation.lean` |
| `StatementsCheck.lean` | the pinned text plus new sections: implementation theorems, the audit equalities, values of the parameters, encoders and key layout. The one changed line is the `#print` of `Model.KeccakState`, now an abbreviation | `example : leanXMSS.Model.KeccakState = Vector UInt64 25 := rfl` next to it |
| `Model/RandomPermutationModel.lean` | `KeccakState` is an abbreviation of `leanXMSS.KeccakState`, the same type `Vector UInt64 25` | the same `example` |
| Other `Model/` files | unchanged | `git diff 3b90ffe -- formal/Model` |
| `Scheme/Keccak.lean`, `Scheme/Shake.lean` | moved to `Scheme/Core/`, which imports only Lean's `Init`. SHAKE256 now flattens the squeezed blocks once (`readPrefix`) instead of once per byte | `Audit/Migration.lean`: `Keccak.keccak256With_eq` and `Keccak.shake256With_eq` (via `readPrefix_eq`) |
| `Scheme/Spec.lean` | upstream's algorithms word for word. The prelude moved to `Scheme/Core/Reference.lean`. The new `oracleShake` adapts `shake256` to the reference's read lengths | `Audit/Migration.lean`: `Spec.keygen_eq`, `Spec.sign_eq` (through `randomizer_eq` and `path_eq`), `Spec.verify_eq`, pinned in `StatementsCheck.lean` |
| Parameters, `TAG`, `CONTEXT`, `FRAME`, address types, `be`, `toNat`, `adrs`, `SecretKey` | moved to `Scheme/Core/Reference.lean` | pinned by value or by `#print` in `StatementsCheck.lean` |
| `chunks` | moved to `Scheme/Core/Reference.lean` as a first-order recursion instead of `List.toChunks` | `Audit/Migration.lean`: `chunks_eq`; `Proof/Spec/Lists.lean`: `chunks_eq_toChunks` |
| `Tests/Spec.lean` | the `#guard` that signs at leaf index 235 of `lowSecretKey` is replaced by a comment. It is the one evaluation that rebuilds 2^10 one-time keys | `Tests/SigningCorpus.jsonl` replays the same key, index, message and signature through both native runners |

`Proof/` changed where it referred to moved definitions. It also gained the bridges to the fast
implementation and the forward-query proof (`Proof/Spec/Forward.lean`, `ForwardQueries.lean`). The
edits to upstream proof files are small:

- The generic algorithms of `Proof/Signing/Generic.lean` (`Gen.th` to `Gen.verify`) moved to
  `Scheme/Core/Reference.lean`, where they are the reference. `XofRead` and `xofBytes` moved there
  from `Proof/Generic/HashSignatures.lean`, so that the reference states its own read lengths. The
  equalities between the specification and these algorithms stay in `Proof/Signing/Generic.lean`.
- Proofs that unfold `chunks` first rewrite it to `toChunks` with `chunks_eq_toChunks`
  (`Proof/Correctness/Fixed.lean`, `Proof/Quantum/Xmss/`, and `BridgeOts`, `BridgeVerify`, `Codec`,
  `Counted` and `Decode` in `Proof/Spec/`).
- Proofs about SHAKE256's squeeze go through `readPrefix` (`Proof/Quantum/Xmss/Switch.lean`,
  `Proof/Transfer/Lanes.lean`, `Proof/Transfer/CostCombinators.lean`). `Proof/Transfer/Lanes.lean` also
  writes `Digest256.toBytes d` for `d.toBytes` in two statements.

Every build checks `Proof/` with the kernel. `AxiomsCheck.lean` checks its axioms, and now also those of
the audit equalities and of the fast implementation's theorems.

## How the pinned copy is checked

The pinned text is kept in `Audit/Pin3b90ffe/`, which nothing else imports. `Audit/Migration.lean`
proves key generation, the path, signing and verification equal to it. The check stays in the build,
so a later edit to the reference that changes what it computes fails the build.

## What a reader of the audit should read anew

1. `Statements/Implementation.lean`. These are new claims, not covered by the audit:
   - the fast runners agree with the specification on every input;
   - the specification only makes forward queries to the permutation;
   - bounded, cached and parallel signing agree with the specification's search.
2. The executable trust boundary. The theorems are about Lean definitions. The runners execute their
   compiled code, so they also trust Lean's compiler and runtime. The shared import policy
   (`vendor/hashsig-tools/HashSigTools/Runner/ImportPolicy.lean`) and the two
   import checks ensure that neither runner links an `@[extern]` or `@[implemented_by]` override, and that
   the reference runner links no `@[csimp]` substitution.
3. `Audit/Pin3b90ffe/` against `3b90ffe` (`scripts/check_audit_copy.py`, or `git diff` after undoing the
   namespace), and the statements of `Audit/Migration.lean` in `StatementsCheck.lean`.
4. Optionally, `Scheme/Core/Reference.lean`, the readable reference. The equalities above make reading it
   unnecessary for the audit's conclusions.

## Re-checking

```sh
cd formal
lake build                              # every proof, StatementsCheck, AxiomsCheck, Tests
python3 scripts/check_audit_copy.py     # Audit/Pin3b90ffe/ is the pinned text
git diff 3b90ffe -- Statements Model StatementsCheck.lean
```

Still open: independent kernel replays (nanoda and other external checkers) of the audit pin and of this
tree. For leanSPHINCS on a 94 GB shared host, nanoda needed over 80 GB, so the run needs a larger or
idle machine.
