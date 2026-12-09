module

public import Proof.Keygen.LeafInputs

section

@[expose] public section

/-!
# A verified forgery's leaf input is cached

In every execution of `detailedGameWithCache` whose forgery verifies, the forgery's digest decodes
to an encoding and the final cache holds the leaf input of the endpoints recovered from the forged
chain values (`capped_detailed_execution_verified_leaf_cached`, and
`capped_detailed_execution_verified_leaf_cached_as` for a given decoding).
`Proof/SecondLane/Leaf.lean` uses it.
-/

open OracleComp OracleSpec

namespace leanXmss.Security

theorem capped_detailed_execution_verified_leaf_cached
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (hverified : execution.1.verified = true) :
    ∃ encoding output,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter execution.1.secretKey.root
          execution.1.forgery.leafIndex
          (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
          some encoding ∧
      execution.2
        (Concrete.CacheView.leafInput execution.1.secretKey.parameter
          execution.1.forgery.leafIndex
          (recoveredEndpoints
            (fun chain => Concrete.CacheView.chainStep execution.2
              execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
            encoding execution.1.forgery.signature.chainValue)) = some output := by
  have hparameter :=
    (capped_detailed_execution_key_components_consistent adversary execution hmem).1
  obtain ⟨adversaryCache, hverify⟩ := capped_detailed_execution_verify_mem adversary execution hmem
  rw [hverified] at hverify
  rw [← hparameter, (capped_detailed_execution_keygen_eval adversary execution hmem).2.2]
  exact Concrete.CacheReplay.verify_true_leaf_query_cached_in_largerCache execution.1.publicKey
    execution.1.forgery.leafIndex execution.1.forgery.message execution.1.forgery.signature
    adversaryCache execution.2 execution.2 hverify le_rfl

theorem capped_detailed_execution_verified_leaf_cached_as
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hgame : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary))
    (encoding : Encoding) (hverified : execution.1.verified = true)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter execution.1.secretKey.root
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some encoding) :
    ∃ output, execution.2
      (Concrete.CacheView.leafInput execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep execution.2
            execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
          encoding execution.1.forgery.signature.chainValue)) = some output := by
  obtain ⟨actualEncoding, output, hactualDecode, hcached⟩ :=
    capped_detailed_execution_verified_leaf_cached adversary execution hgame hverified
  have hencoding : actualEncoding = encoding := by
    rw [hdecode] at hactualDecode
    exact Option.some.inj hactualDecode.symm
  subst actualEncoding
  exact ⟨output, hcached⟩

end leanXmss.Security
end

end
