module

public import Model.SigningCost

/-!
# The costs of the honest parties

The worst case of key generation, of one signature and of one verification, in calls of `π`, with
probability one over the random permutation.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXmss.Model

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The honest parties' worst case: with probability one over the random permutation, key generation
from any seed makes at most `keygenCalls` calls of `π`, a signature under the key of any seed, at any
index, at most `signCalls`, and a verification of any message and signature at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (keygenCalls signCalls verifyCalls : ℕ) : Prop where
  keygen : ∀ seed : Seed,
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed))}[keygenCalls < out.2] = 0
  sign : ∀ (seed : Seed) (index : Index) (message : Message),
    Pr{let out ← runWithRandomPermutation (do
        let (_, secretKey) ← scheme.generateKeys seed
        withQueryCost permutationCallCost (scheme.sign secretKey index message))}[
      signCalls < out.2] = 0
  verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey message signature))}[
      verifyCalls < out.2] = 0

end leanXmss.Model

end
