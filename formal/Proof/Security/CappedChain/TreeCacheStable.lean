module

public import Proof.Security.CappedChain.SourceDirectTrace
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# Key generation's cache answers the trees

`TreeCacheStable` says that over any larger cache every valid subtree runs without a fresh
query and returns its value replayed from the cache. Key generation's cache is so
(`keygen_support_treeCacheStable`), and authentication paths
replayed from it stay fixed (`TreeCacheStable.authenticationPath_eq`).
-/

open OracleComp OracleSpec

namespace leanXmss.Security.CappedChain

def TreeCacheStable
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec) : Prop :=
  ∀ (levels : Nat) (node : MerkleNode),
    levels ≤ treeHeight → TreeSubtreeValid levels node →
    ∀ (largerCache : QueryCache HashSpec), cache ≤ largerCache →
    (simulateQ randomOracle
      (Concrete.treeNode parameter secret levels node :
        OracleComp HashSpec Digest)).run largerCache =
      pure (Concrete.CacheReplay.treeNode cache parameter secret levels node,
        largerCache)

theorem TreeCacheStable.treeNode_eq
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (cache : QueryCache HashSpec)
    (hstable : TreeCacheStable parameter secret cache)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache) :
    Concrete.CacheReplay.treeNode cache parameter secret levels node =
      Concrete.CacheReplay.treeNode largerCache parameter secret levels node := by
  have hrun := hstable levels node hlevels hvalid largerCache hle
  have hmem :
      (Concrete.CacheReplay.treeNode cache parameter secret levels node,
        largerCache) ∈ support
          ((simulateQ randomOracle
            (Concrete.treeNode parameter secret levels node :
              OracleComp HashSpec Digest)).run largerCache) := by
    rw [hrun]
    simp
  have hreplay := Concrete.CacheReplay.eval_answerFn_finalCache_eq_of_mem_support
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest)
    largerCache largerCache
      (Concrete.CacheReplay.treeNode cache parameter secret levels node) hmem
  rw [Concrete.CacheReplay.eval_treeNode] at hreplay
  exact hreplay.symm

theorem TreeCacheStable.authenticationPath_eq
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (hstable : TreeCacheStable secretKey.parameter secretKey.chainStart cache)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache)
    (leafIndex : LeafIndex) :
    Concrete.CacheReplay.authenticationPath cache secretKey leafIndex =
      Concrete.CacheReplay.authenticationPath largerCache secretKey leafIndex := by
  funext level
  exact TreeCacheStable.treeNode_eq secretKey.parameter secretKey.chainStart
    cache hstable level.val (Concrete.authenticationPathNode leafIndex level)
      (by omega) (authenticationPathNode_subtreeValid leafIndex level)
        largerCache hle

end leanXmss.Security.CappedChain

namespace leanXmss.Security

theorem keygen_support_treeCacheStable
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeyResult : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    CappedChain.TreeCacheStable keyResult.1.2.parameter keyResult.1.2.chainStart
      keyResult.2 := by
  obtain ⟨parameter, secret, result, hkey, hresult⟩ :=
    Concrete.keygen_support_rootTree keyResult hkeyResult
  rw [hkey]
  intro levels node hlevels hvalid largerCache hle
  refine ((Concrete.CacheReplay.honestKeygen_runsBelow_treeNode hresult levels node hlevels
    hvalid).run_eq largerCache hle).trans ?_
  rw [Concrete.CacheReplay.eval_treeNode]
  rfl

end leanXmss.Security
end

end
