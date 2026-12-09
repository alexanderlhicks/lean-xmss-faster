module

public import Proof.Classification.ConcreteForgery

section

@[expose] public section

/-!
# Verification read from a cache

`verifyFromCache` runs the verifier with every hash answer read from a query cache (`CacheView`):
`rootFromCache` recomputes the root a signature reaches, which it compares with the public key.
`verifyFromCache_eq_true_iff` unfolds acceptance, and `sameLeafIndex_badEvent_of_verifyFromCache`
turns two distinct accepted signatures at one leaf index into a `SameLeafIndexBadEventOccurs` event
in the cache.
-/

open OracleSpec

namespace leanXmss.Security.Concrete

/-- The root a signature reaches from the message, if its digest decodes. -/
noncomputable def rootFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) : Option Digest :=
  match TargetSum.decodeDigest
      (CacheView.encodingHash cache publicKey.parameter publicKey.root leafIndex
        (message, signature.randomness)) with
  | none => none
  | some encoding =>
      some (Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
        (signaturePath signature) 0 treeHeight
        (CacheView.leafHash cache publicKey.parameter leafIndex
          (leanXmss.Security.recoveredEndpoints
            (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
            encoding signature.chainValue)))

noncomputable def verifyFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) : Bool :=
  match rootFromCache cache publicKey leafIndex message signature with
  | none => false
  | some root => decide (root = publicKey.root)

theorem verifyFromCache_eq_true_iff (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    verifyFromCache cache publicKey leafIndex message signature = true ↔
      ∃ encoding,
        TargetSum.decodeDigest
          (CacheView.encodingHash cache publicKey.parameter publicKey.root leafIndex
            (message, signature.randomness)) = some encoding ∧
        Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
          (signaturePath signature) 0 treeHeight
          (CacheView.leafHash cache publicKey.parameter leafIndex
            (leanXmss.Security.recoveredEndpoints
              (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
              encoding signature.chainValue)) = publicKey.root := by
  unfold verifyFromCache rootFromCache
  split <;> rename_i hroot
  · split at hroot <;> rename_i hdecode
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨encoding, hencoding, _⟩
      rw [hdecode] at hencoding
      cases hencoding
    · cases hroot
  · split at hroot <;> rename_i hdecode
    · cases hroot
    · cases hroot
      simp only [decide_eq_true_eq]
      constructor
      · intro htop
        exact ⟨_, hdecode, htop⟩
      · rintro ⟨encoding, hencoding, htop⟩
        rw [hdecode] at hencoding
        cases hencoding
        exact htop

/-- Two distinct accepted openings at one leaf index yield a concrete cache-level bad event. -/
theorem sameLeafIndex_badEvent_of_verifyFromCache
    (cache : QueryCache HashSpec) (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signedMessage forgedMessage : Message)
    (signedSignature forgedSignature : Signature)
    (hsigned : verifyFromCache cache publicKey leafIndex signedMessage signedSignature = true)
    (hforged : verifyFromCache cache publicKey leafIndex forgedMessage forgedSignature = true)
    (hstrong : signedMessage ≠ forgedMessage ∨ signedSignature ≠ forgedSignature) :
    ∃ signedEncoding forgedEncoding,
      ∃ hsignedEncoding : TargetSum.decodeDigest
        (CacheView.encodingHash cache publicKey.parameter publicKey.root leafIndex
          (signedMessage, signedSignature.randomness)) = some signedEncoding,
      ∃ _hforgedEncoding : TargetSum.decodeDigest
        (CacheView.encodingHash cache publicKey.parameter publicKey.root leafIndex
          (forgedMessage, forgedSignature.randomness)) = some forgedEncoding,
      ∃ event, SameLeafIndexBadEventOccurs cache publicKey.parameter publicKey.root leafIndex
        signedMessage forgedMessage signedEncoding forgedEncoding
        signedSignature forgedSignature
        (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2 event := by
  obtain ⟨signedEncoding, hsignedEncoding, hsignedRoot⟩ :=
    (verifyFromCache_eq_true_iff cache publicKey leafIndex signedMessage signedSignature).mp hsigned
  obtain ⟨forgedEncoding, hforgedEncoding, hforgedRoot⟩ :=
    (verifyFromCache_eq_true_iff cache publicKey leafIndex forgedMessage forgedSignature).mp hforged
  obtain ⟨event, hevent⟩ := Concrete.sameLeafIndex_forgery_has_badEvent
    cache publicKey.parameter publicKey.root leafIndex signedMessage forgedMessage
    signedEncoding forgedEncoding signedSignature forgedSignature
    hsignedEncoding hforgedEncoding (hforgedRoot.trans hsignedRoot.symm) hstrong
  exact ⟨signedEncoding, forgedEncoding, hsignedEncoding, hforgedEncoding, event, hevent⟩

end leanXmss.Security.Concrete
end

end
