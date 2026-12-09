module

public import Proof.Causal.ActionTrace
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# The returned chain coordinates as a list

`returnedChainValueIndexList` lists the chain coordinates the returned signatures send at a chain,
with every later digit on the same chain key (`chainSuffixValueIndices`); its members are exactly the `ReturnedChainValueIndex` coordinates
(`mem_returnedChainValueIndexList_iff`). A signing action with a signature in an attacker's trace is
returned in its signing log (`AttackerActionTrace.sign_mem_toSigningLog`).
-/

namespace leanXmss.Security.CappedChain

open OracleSpec

noncomputable def chainSuffixValueIndices (key : ChainKey) (start : Digit) :
    List ChainValueIndex :=
  ((Finset.univ.filter fun later : Digit => start ≤ later).toList.map fun later =>
    (key, later))

@[simp]
theorem mem_chainSuffixValueIndices_iff
    (key candidateKey : ChainKey) (start candidate : Digit) :
    (candidateKey, candidate) ∈ chainSuffixValueIndices key start ↔
      candidateKey = key ∧ start ≤ candidate := by
  simp [chainSuffixValueIndices, and_comm, eq_comm]

noncomputable def returnedChainValueIndexList
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) :
    List ChainValueIndex :=
  (log.flatMap fun entry =>
    match entry.2 with
    | none => []
    | some signature =>
        match TargetSum.decodeDigest
            (Concrete.CacheView.encodingHash cache secretKey.parameter secretKey.root
              entry.1.leafIndex (entry.1.message, signature.randomness)) with
        | none => []
        | some encoding =>
            chainSuffixValueIndices entry.1.leafIndex (encoding chain)).dedup

@[simp]
theorem mem_returnedChainValueIndexList_iff
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (index : ChainValueIndex) :
    index ∈ returnedChainValueIndexList cache secretKey log chain ↔
      ReturnedChainValueIndex cache secretKey log chain index := by
  simp only [returnedChainValueIndexList, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨entry, hentry, hindex⟩
    cases hsignature : entry.2 with
    | none => simp [hsignature] at hindex
    | some signature =>
        simp only [hsignature] at hindex
        cases hdecode : TargetSum.decodeDigest
            (Concrete.CacheView.encodingHash cache secretKey.parameter secretKey.root
              entry.1.leafIndex (entry.1.message, signature.randomness)) with
        | none => simp [hdecode] at hindex
        | some encoding =>
            simp only [hdecode] at hindex
            have hsuffix := (mem_chainSuffixValueIndices_iff
              entry.1.leafIndex index.1 (encoding chain) index.2).1 hindex
            exact ⟨entry.1, signature, encoding,
              ⟨entry, hentry, rfl, hsignature⟩, hdecode, hsuffix.1, hsuffix.2⟩
  · rintro ⟨request, signature, encoding,
      ⟨entry, hentry, hrequest, hsignature⟩, hdecode, hkey, hdigit⟩
    subst request
    refine ⟨entry, hentry, ?_⟩
    simp only [hsignature, hdecode]
    exact (mem_chainSuffixValueIndices_iff
      entry.1.leafIndex index.1 (encoding chain) index.2).2 ⟨hkey, hdigit⟩

theorem AttackerActionTrace.sign_mem_toSigningLog
    (trace : AttackerActionTrace) (request : SignRequest) (signature : Signature)
    (hmem : AttackerAction.sign request (some signature) ∈ trace) :
    SigningTranscript.Returned trace.toSigningLog request signature := by
  refine ⟨⟨request, some signature⟩, ?_, rfl, rfl⟩
  exact List.mem_filterMap.mpr ⟨.sign request (some signature), hmem, rfl⟩

end leanXmss.Security.CappedChain
end

end
