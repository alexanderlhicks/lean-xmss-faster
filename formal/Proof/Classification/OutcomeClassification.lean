module

public import Proof.Replay.EncodingDigest

section

@[expose] public section

/-!
# A winning outcome has a cache-level bad event

`ConcreteOutcomeConsistent cache outcome` says that the outcome's public key, verdict and returned
signatures are what `cache` replays. Read in such a cache, a winning outcome has a bad event
(`winning_outcome_has_badEvent`) at a signed or an unsigned leaf index (`OutcomeBadEventOccurs`).
-/

open OracleComp OracleSpec ENNReal
open scoped BigOperators

namespace leanXmss.Security

def SigningTranscript.Returned (log : QueryLog SigningSpec)
    (request : SignRequest) (signature : Signature) : Prop :=
  ∃ entry ∈ log, entry.1 = request ∧ entry.2 = some signature

structure ConcreteOutcomeConsistent (cache : QueryCache HashSpec)
    (outcome : GameOutcome) : Prop where
  key : outcome.publicKey =
    Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey
  secretRoot : outcome.secretKey.root = outcome.publicKey.root
  verification : outcome.verified = Concrete.verifyFromCache cache outcome.publicKey
    outcome.forgery.leafIndex outcome.forgery.message outcome.forgery.signature
  signing : ∀ request signature, SigningTranscript.Returned outcome.signingLog request signature →
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      signature = Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
        request.leafIndex signature.randomness encoding

noncomputable def OutcomeBadEventOccurs (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (event : BadEvent) : Prop :=
  outcome.verified = true ∧
  ((∃ request signature signedEncoding forgedEncoding,
    ∃ hsignedEncoding : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
        (request.message, signature.randomness)) = some signedEncoding,
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some forgedEncoding ∧
    SigningTranscript.Returned outcome.signingLog request signature ∧
    request.leafIndex = outcome.forgery.leafIndex ∧
    Concrete.SameLeafIndexBadEventOccurs cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
      request.message outcome.forgery.message signedEncoding forgedEncoding
      signature outcome.forgery.signature
      (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2 event) ∨
  (∃ forgedEncoding,
    ∃ hforgedValid : TargetSum.Valid forgedEncoding,
    (¬ ∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
        request.leafIndex = outcome.forgery.leafIndex) ∧
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some forgedEncoding ∧
    Concrete.FreshLeafIndexBadEventOccurs cache outcome.secretKey.parameter
      outcome.forgery.leafIndex forgedEncoding outcome.forgery.signature
      (outcome.secretKey.chainStart outcome.forgery.leafIndex)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
          outcome.forgery.leafIndex outcome.forgery.signature.randomness forgedEncoding))
      hforgedValid event))

/-- Every consistent winning execution has one of the concrete cache-level bad events. -/
theorem winning_outcome_has_badEvent (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (hconsistent : ConcreteOutcomeConsistent cache outcome)
    (hwin : outcome.won = true) :
    ∃ event, OutcomeBadEventOccurs cache outcome event := by
  obtain ⟨_, hnotContains, hverifed⟩ := outcome.won_eq_true_iff.mp hwin
  have hforgedVerify :
      Concrete.verifyFromCache cache outcome.publicKey outcome.forgery.leafIndex
        outcome.forgery.message outcome.forgery.signature = true := by
    rw [← hconsistent.verification]
    exact hverifed
  rw [hconsistent.key] at hforgedVerify
  have hparam : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).parameter =
      outcome.secretKey.parameter := by
    rw [Concrete.CacheReplay.publicKeyFromCache]
  have hpkRoot : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).root =
      outcome.secretKey.root := by
    rw [hconsistent.secretRoot, hconsistent.key]
  by_cases hsigned : ∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
      request.leafIndex = outcome.forgery.leafIndex
  · obtain ⟨request, signature, hentry, hleafIndex⟩ := hsigned
    obtain ⟨signedEncoding, hsignedEncoding, hsignature⟩ :=
      hconsistent.signing request signature hentry
    have hsignedVerify :
        Concrete.verifyFromCache cache
          (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey)
          request.leafIndex request.message signature = true := by
      rw [hsignature]
      refine Concrete.CacheReplay.verifyFromCache_signWithEncoding cache outcome.secretKey
        request.leafIndex request.message signature.randomness signedEncoding hsignedEncoding ?_
      rw [hconsistent.secretRoot, hconsistent.key, Concrete.CacheReplay.publicKeyFromCache]
    have hstrong : request.message ≠ outcome.forgery.message ∨
        signature ≠ outcome.forgery.signature := by
      by_contra hsame
      push Not at hsame
      apply hnotContains
      obtain ⟨entry, hmem, hrequest, hsignatureEntry⟩ := hentry
      refine ⟨entry, hmem, ?_, ?_⟩
      · rw [hrequest]
        exact congrArg₂ SignRequest.mk hleafIndex hsame.1
      · rw [hsignatureEntry]
        exact congrArg some hsame.2
    rw [← hleafIndex] at hforgedVerify
    obtain ⟨actualSignedEncoding, forgedEncoding, hactualSignedEncoding,
      hforgedEncoding, event, hevent⟩ :=
      Concrete.sameLeafIndex_badEvent_of_verifyFromCache cache
        (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey) request.leafIndex
        request.message outcome.forgery.message signature outcome.forgery.signature
        hsignedVerify hforgedVerify hstrong
    generalize hp : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).parameter = p
      at hactualSignedEncoding hforgedEncoding hevent
    obtain rfl : p = outcome.secretKey.parameter := hp.symm.trans hparam
    generalize hr : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).root = r
      at hactualSignedEncoding hforgedEncoding hevent
    obtain rfl : r = outcome.secretKey.root := hr.symm.trans hpkRoot
    exact ⟨event, hverifed, Or.inl ⟨request, signature, actualSignedEncoding,
      forgedEncoding, hactualSignedEncoding, hforgedEncoding, hentry, hleafIndex, hevent⟩⟩
  · obtain ⟨forgedEncoding, hforgedEncoding, hroot⟩ :=
      (Concrete.verifyFromCache_eq_true_iff cache
        (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey)
        outcome.forgery.leafIndex outcome.forgery.message outcome.forgery.signature).mp
        hforgedVerify
    have hpublicRoot : (Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey).root =
        Concrete.CacheReplay.treeNode cache outcome.secretKey.parameter
          outcome.secretKey.chainStart treeHeight Concrete.rootNode := by
      rw [Concrete.CacheReplay.publicKeyFromCache]
    rw [hparam, hpublicRoot] at hroot
    rw [hparam, hpkRoot] at hforgedEncoding
    have hhonestRoot := Concrete.CacheReplay.authenticationPath_ascends_to_root cache
      outcome.secretKey outcome.forgery.leafIndex outcome.forgery.signature.randomness
      forgedEncoding
    have hforgedValid := (TargetSum.decodeDigest_eq_some_iff.mp hforgedEncoding).2
    obtain ⟨event, hevent⟩ := Concrete.freshLeafIndex_forgery_has_badEvent cache
      outcome.secretKey.parameter outcome.forgery.leafIndex forgedEncoding
      outcome.forgery.signature (outcome.secretKey.chainStart outcome.forgery.leafIndex)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey outcome.forgery.leafIndex
          outcome.forgery.signature.randomness forgedEncoding)) hforgedValid
      (hroot.trans hhonestRoot.symm)
    exact ⟨event, hverifed, Or.inr ⟨forgedEncoding, hforgedValid, hsigned,
      hforgedEncoding, hevent⟩⟩

end leanXmss.Security
end

end
