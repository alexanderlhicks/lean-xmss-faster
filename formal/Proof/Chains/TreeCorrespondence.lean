module

public import Proof.Chains.Keygen
import all Init.Data.Array.Basic

section

@[expose] public section

/-!
# Key generation over two chain tables

Two key generations whose chains were presampled into different tables run with equal outputs, and
their final caches replay the same tree.
-/

open OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.CappedChain

open Concrete.CacheReplay

theorem GlobalTreeCacheCorrespondence.replayLeaves
    (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftCache rightCache : QueryCache HashSpec)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (htree : GlobalTreeCacheCorrespondence parameter leftEndpoints
      rightEndpoints leftCache rightCache)
    (hleftReplay : ReplayEndpointsMatch parameter leftStart leftEndpoints leftCache)
    (hrightReplay : ReplayEndpointsMatch parameter rightStart rightEndpoints rightCache) :
    LeafReplayOutputsCorrespond parameter leftStart rightStart leftCache rightCache := by
  intro key
  rw [← hleftReplay key, ← hrightReplay key]
  exact htree.leaves key

section Replay

variable {parameter : PublicParameter} {leftStart rightStart : ChainKey → ChainIndex → Digest}
  {leftWarm rightWarm leftCache rightCache : QueryCache HashSpec}

theorem KeygenRunRelation.leftReplayEndpoints
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    ReplayEndpointsMatch parameter leftStart (keyOneTimePublicKey leftWarm parameter leftStart)
      leftCache :=
  fun key => (hleftWarm.keyOneTimePublicKey_eq hrel.1 key).symm

theorem KeygenRunRelation.rightReplayEndpoints
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    ReplayEndpointsMatch parameter rightStart (keyOneTimePublicKey rightWarm parameter rightStart)
      rightCache :=
  fun key => (hrightWarm.keyOneTimePublicKey_eq hrel.2.1 key).symm

/-- Over free inputs: at two concrete inputs the kernel would compare their `Range`s by evaluating
them. -/
theorem digestAt_eq_of_hashCacheLookup_eq {leftCache rightCache : QueryCache HashSpec}
    {left right : HashInput} (h : hashCacheLookup leftCache left = hashCacheLookup rightCache right) :
    Concrete.CacheView.digestAt leftCache left = Concrete.CacheView.digestAt rightCache right := by
  unfold hashCacheLookup at h
  unfold Concrete.CacheView.digestAt
  split <;> split <;> simp_all

theorem KeygenRunRelation.keyLeafHash_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) (key : ChainKey) :
    Concrete.CacheView.digestAt leftCache (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey leftCache parameter leftStart key)) =
      Concrete.CacheView.digestAt rightCache (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey rightCache parameter rightStart key)) :=
  digestAt_eq_of_hashCacheLookup_eq (GlobalTreeCacheCorrespondence.replayLeaves parameter leftStart
    rightStart leftCache rightCache _ _ hrel.2.2 (KeygenRunRelation.leftReplayEndpoints hleftWarm hrel)
    (KeygenRunRelation.rightReplayEndpoints hrightWarm hrel) key)

theorem KeygenRunRelation.treeNode_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    ∀ (levels : Nat) (node : MerkleNode),
      treeNode leftCache parameter (fun leafIndex => leftStart leafIndex) levels node =
        treeNode rightCache parameter (fun leafIndex => rightStart leafIndex) levels node := by
  intro levels
  induction levels with
  | zero =>
      intro node
      rw [treeNode_zero_eq, treeNode_zero_eq]
      exact KeygenRunRelation.keyLeafHash_eq hleftWarm hrightWarm hrel node
  | succ levels ih =>
      intro node
      rw [treeNode_succ_eq, treeNode_succ_eq, ih, ih]
      split
      · unfold Concrete.CacheView.merkleHash Concrete.CacheView.digestAt
        rw [hrel.2.2.merkle _ (merkleHashInput_merkleInput _ _ _ _ _)]
      · rfl

theorem KeygenRunRelation.authenticationPath_eq
    (hleftWarm : ChainsWarm parameter leftStart leftWarm)
    (hrightWarm : ChainsWarm parameter rightStart rightWarm)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache)
    (leafIndex : LeafIndex) (leftRoot rightRoot : Digest) :
    authenticationPath leftCache (startSecretKey parameter leftRoot leftStart) leafIndex =
      authenticationPath rightCache (startSecretKey parameter rightRoot rightStart) leafIndex := by
  funext level
  exact KeygenRunRelation.treeNode_eq hleftWarm hrightWarm hrel level.val _

end Replay

/-- Key generation from two presampled trajectory materials couples with equal outputs. -/
theorem relTriple_programmedMaterial_honestKeygenFrom_run
    (parameter : PublicParameter) (left right : GlobalChainTrajectoryMaterial)
    (hleft : left ∈ support (programmedGlobalChainTrajectoryMaterial parameter))
    (hright : right ∈ support (programmedGlobalChainTrajectoryMaterial parameter)) :
    RelTriple
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter left.1)).run
        left.2.2)
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter right.1)).run
        right.2.2)
      (KeygenRunResult parameter left.1 right.1 left.2.2 right.2.2) :=
  relTriple_honestKeygenFrom_run
    (programmedGlobalChainTrajectoryMaterial_chainsWarm parameter left hleft)
    (programmedGlobalChainTrajectoryMaterial_chainsWarm parameter right hright)
    left.2.2 right.2.2
    (programmedGlobalChainTrajectoryMaterial_initialRelation parameter left right hleft hright)

end leanXMSS.Security.CappedChain
end

end
