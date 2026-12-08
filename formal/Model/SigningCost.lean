module

public import Model.SignatureScheme

@[expose] public section

/-!
# The cost of signing

A signature scheme signs within a number of permutation calls except with a small probability, over
the seed and the random permutation.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXmss.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- Signing within `calls` permutation calls except with probability `failure`: for every index and
message, after key generation from a uniform seed, the signer returns no signature or makes more than
`calls` calls of `π` with probability at most `failure`, over the seed and the random permutation. -/
def SignsWithin
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (calls : ℕ) (failure : ℝ≥0∞) : Prop :=
  ∀ (index : Index) (message : Message),
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM scheme.sampleSeed
        let (_, secretKey) ← scheme.generateKeys seed
        withQueryCost permutationCallCost (scheme.sign secretKey index message))}[
      out.1 = none ∨ calls < out.2] ≤ failure

end leanXmss.Model
