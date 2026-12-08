module

public import Proof.Security.CappedChain.ReturnedChainValueCoverage
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# Writing and replaying a signature's chain values

`replaceSignatureChainValue` overwrites one chain value of a signature,
as the causal simulation does when it reveals one. Over a cache extending key generation's, the
chain values of `Concrete.CacheReplay.signWithEncoding`
are the honest values `keygenChainValueTable` at the signed coordinates
(`Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable`).
-/

open OracleComp OracleSpec

namespace leanXmss.Security.CappedChain

/-- Overwrite one chain value of a signature. -/
def replaceSignatureChainValue
    (signature : Signature) (chain : ChainIndex) (value : Digest) : Signature :=
  { signature with chainValue := Function.update signature.chainValue chain value }

@[simp]
theorem replaceSignatureChainValue_same
    (signature : Signature) (chain : ChainIndex) (value : Digest) :
    (replaceSignatureChainValue signature chain value).chainValue chain = value := by
  simp [replaceSignatureChainValue]

theorem replaceSignatureChainValue_other
    (signature : Signature) (chain candidate : ChainIndex) (value : Digest)
    (hne : candidate ≠ chain) :
    (replaceSignatureChainValue signature chain value).chainValue candidate =
      signature.chainValue candidate := by
  simp [replaceSignatureChainValue, Function.update_of_ne hne]

theorem Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (randomness : Randomness) (encoding : Encoding)
    (chain : ChainIndex) :
    (Concrete.CacheReplay.signWithEncoding largerCache keyResult.1.2
      leafIndex randomness encoding).chainValue chain =
      keygenChainValueTable keyResult.2 keyResult.1.2 chain
        (leafIndex, encoding chain) := by
  have hwalk := Concrete.keygen_chainWalk_eq_of_cache_le keyResult hkeygen
    largerCache hle leafIndex chain (encoding chain).val
    (Nat.le_pred_of_lt (encoding chain).isLt)
  simp only [Concrete.CacheReplay.signWithEncoding,
    Concrete.CacheReplay.signedChainValues, keygenChainValueTable]
  exact hwalk.symm

end leanXmss.Security.CappedChain
end

end
