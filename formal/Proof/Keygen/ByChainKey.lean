module

public import Proof.Replay.VerifyPath

section

@[expose] public section

/-!
# Key generation's cache, by chain key

The facts of `Proof/Keygen/TreeBound.lean`, `Proof/Keygen/Cache.lean` and
`Proof/Keygen/LeafInputs.lean` about a leaf index, read at the chain key lane 1's tables name it by.
-/

open OracleComp OracleSpec

namespace leanXmss.Security

theorem Concrete.keygen_cache_unique_keyChainAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (chain : ChainIndex) (step : ChainStep)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter (key.chainDomain chain step) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter (key.chainDomain chain step) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right :=
  Concrete.keygen_cache_unique_chainAddress keyResult hmem key chain step
    left right leftOutput rightOutput hleftP hrightP hleft hright

/-- Key generation's cache holds the honest leaf of every one-time key. -/
theorem Concrete.keygen_cache_has_keyLeafInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) :
    ∃ output,
      keyResult.2 (Concrete.CacheView.keyLeafInput keyResult.1.2.parameter key
        (Concrete.CacheReplay.keyOneTimePublicKey keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.keyChainStart key)) = some output :=
  Concrete.keygen_cache_has_leafInput keyResult hmem key

theorem Concrete.keygen_cache_unique_keyLeafAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter key.leafDomain left)
    (hrightP : AtHashAddress keyResult.1.2.parameter key.leafDomain right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right :=
  Concrete.keygen_cache_unique_leafAddress keyResult hmem key
    left right leftOutput rightOutput hleftP hrightP hleft hright

/-- A distinct leaf payload at a one-time key's leaf address is absent after key generation. -/
theorem Concrete.keygen_cache_keyLeafInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (endpoints : ChainIndex → Digest)
    (hne : endpoints ≠ Concrete.CacheReplay.keyOneTimePublicKey keyResult.2
      keyResult.1.2.parameter keyResult.1.2.keyChainStart key) :
    keyResult.2 (Concrete.CacheView.keyLeafInput keyResult.1.2.parameter key endpoints) =
      none :=
  Concrete.keygen_cache_leafInput_eq_none_of_ne keyResult hmem key endpoints hne

end leanXmss.Security
end

end
