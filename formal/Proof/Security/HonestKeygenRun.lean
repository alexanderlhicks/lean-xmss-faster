module

public import Proof.Security.AuthenticationPathNodes

section

@[expose] public section

/-!
# Runs inside key generation's honest computation

A lazy random-oracle run of `Concrete.honestKeygen` is a run of the tree, ending in the final
cache; a tree's run contains a run of each of its subtrees,
and a chain walk's run a run of each of its prefixes. Every replay of such a run is stable in the final
cache and all larger ones.
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Concrete.CacheReplay

/-- A run of a computation that ends below `cache`. -/
def RunsBelow {α : Type} (computation : OracleComp HashSpec α) (cache : QueryCache HashSpec) : Prop :=
  ∃ beforeCache afterCache value,
    (value, afterCache) ∈ support ((simulateQ randomOracle computation).run beforeCache) ∧
      afterCache ≤ cache

theorem RunsBelow.mono {α : Type} {computation : OracleComp HashSpec α}
    {cache largerCache : QueryCache HashSpec} (hrun : RunsBelow computation cache)
    (hle : cache ≤ largerCache) : RunsBelow computation largerCache := by
  obtain ⟨beforeCache, afterCache, value, hmem, hafter⟩ := hrun
  exact ⟨beforeCache, afterCache, value, hmem, hafter.trans hle⟩

/-- A computation that ran below `cache` replays the same from `cache` and from any larger cache. -/
theorem RunsBelow.eval_eq {α : Type} {computation : OracleComp HashSpec α}
    {cache : QueryCache HashSpec} (hrun : RunsBelow computation cache)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache) :
    evalWithAnswerFn (answerFn cache) computation =
      evalWithAnswerFn (answerFn largerCache) computation := by
  obtain ⟨beforeCache, afterCache, value, hmem, hafter⟩ := hrun
  rw [eval_answerFn_largerCache_eq_of_mem_support computation beforeCache afterCache cache value
      hmem hafter,
    eval_answerFn_largerCache_eq_of_mem_support computation beforeCache afterCache largerCache value
      hmem (hafter.trans hle)]

/-- A computation that ran below `cache` reruns from any larger cache as a replay of `cache`. -/
theorem RunsBelow.run_eq {α : Type} {computation : OracleComp HashSpec α}
    {cache : QueryCache HashSpec} (hrun : RunsBelow computation cache)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache) :
    (simulateQ randomOracle computation).run largerCache =
      pure (evalWithAnswerFn (answerFn cache) computation, largerCache) := by
  obtain ⟨beforeCache, afterCache, value, hmem, hafter⟩ := hrun
  rw [eval_answerFn_largerCache_eq_of_mem_support computation beforeCache afterCache cache value
    hmem hafter]
  exact randomOracle_rerun_largerCache_eq_pure_of_mem_support computation beforeCache afterCache
    largerCache value hmem (hafter.trans hle)

theorem runsBelow_bind_left {α β : Type} {first : OracleComp HashSpec α}
    {next : α → OracleComp HashSpec β} {initialCache cache : QueryCache HashSpec} {result : β}
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle (first >>= next)).run initialCache)) :
    ∃ value middleCache,
      (value, middleCache) ∈ support ((simulateQ randomOracle first).run initialCache) ∧
      (result, cache) ∈ support ((simulateQ randomOracle (next value)).run middleCache) ∧
      middleCache ≤ cache := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨value, middleCache⟩, hfirst, hnext⟩ := hmem
  exact ⟨value, middleCache, hfirst, hnext, randomOracle_cache_le _ _ _ hnext⟩

theorem runsBelow_sequenceFin {α : Type} {n : Nat}
    (computation : Fin n → OracleComp HashSpec α) (target : Fin n)
    (initialCache cache : QueryCache HashSpec) (values : Fin n → α)
    (hmem : (values, cache) ∈ support
      ((simulateQ randomOracle (Concrete.sequenceFin computation)).run initialCache)) :
    RunsBelow (computation target) cache := by
  induction n generalizing initialCache with
  | zero => exact Fin.elim0 target
  | succ n ih =>
      rw [Concrete.sequenceFin] at hmem
      obtain ⟨head, headCache, hhead, hrest, hheadLe⟩ := runsBelow_bind_left hmem
      obtain rfl | ⟨tailTarget, rfl⟩ := target.eq_zero_or_eq_succ
      · exact ⟨initialCache, headCache, head, hhead, hheadLe⟩
      · obtain ⟨tail, tailCache, htail, hfinal, _⟩ := runsBelow_bind_left hrest
        simp only [simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hfinal
        rw [← hfinal.2] at htail
        exact ih (fun index => computation index.succ) tailTarget headCache tail htail

section HonestKeygen

variable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
  (initialCache cache : QueryCache HashSpec)
  (result : Digest)

/-- The tree runs as key generation's honest computation. -/
theorem honestKeygen_runsBelow_rootTree
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret : OracleComp HashSpec _)).run
        initialCache)) :
    RunsBelow (Concrete.treeNode parameter secret treeHeight Concrete.rootNode :
      OracleComp HashSpec Digest) cache :=
  ⟨initialCache, cache, result, hmem, le_rfl⟩

end HonestKeygen

/-- A subtree of a tree runs inside the tree's run. -/
theorem RunsBelow.treeNode_subtree (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (levels : Nat) (node : MerkleNode)
    (cache : QueryCache HashSpec) :
    ∀ (height : Nat) (root : MerkleNode), height ≤ treeHeight → TreeSubtreeValid height root →
      levels ≤ height → node.val / 2 ^ (height - levels) = root.val →
      RunsBelow (Concrete.treeNode parameter secret height root : OracleComp HashSpec Digest) cache →
      RunsBelow (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) cache := by
  intro height
  induction height with
  | zero =>
      intro root _ _ hle hnode hrun
      obtain rfl : levels = 0 := by omega
      obtain rfl : node = root := Fin.ext (by simpa using hnode)
      exact hrun
  | succ height ih =>
      intro root hheight hvalid hle hnode hrun
      by_cases hsame : levels = height + 1
      · subst levels
        obtain rfl : node = root := Fin.ext (by simpa using hnode)
        exact hrun
      have hlevel : height < treeHeight := by omega
      obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
      rw [Concrete.treeNode_succ_eq] at hmem
      obtain ⟨left, leftCache, hleft, hrest, hleftLe⟩ := runsBelow_bind_left hmem
      obtain ⟨right, rightCache, hright, _, hrightLe⟩ := runsBelow_bind_left hrest
      have hhalf : node.val / 2 ^ (height - levels) / 2 = root.val := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hnode]
        congr 2
        omega
      have hchild (right : Bool) := childNode_val_of_subtreeValid_succ height root right hvalid
      by_cases hparity : node.val / 2 ^ (height - levels) % 2 = 0
      · exact ih (Concrete.childNode root false) (by omega)
          (childNode_subtreeValid height root false hvalid) (by omega)
          (by rw [hchild false]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          ⟨beforeCache, leftCache, left, hleft, hleftLe.trans hafter⟩
      · exact ih (Concrete.childNode root true) (by omega)
          (childNode_subtreeValid height root true hvalid) (by omega)
          (by rw [hchild true]; simp only [↓reduceIte]; omega)
          ⟨leftCache, rightCache, right, hright, hrightLe.trans hafter⟩

/-- A prefix of a chain walk runs inside the walk's run. -/
theorem RunsBelow.keyChainWalk_prefix {parameter : PublicParameter} {key : ChainKey}
    {chain : ChainIndex} {position : Nat} {value : Digest} {cache : QueryCache HashSpec}
    {steps : Nat} (prefixSteps : Nat) (hprefix : prefixSteps ≤ steps)
    (hrun : RunsBelow (Concrete.keyChainWalk parameter key chain position steps value :
      OracleComp HashSpec Digest) cache) :
    RunsBelow (Concrete.keyChainWalk parameter key chain position prefixSteps value :
      OracleComp HashSpec Digest) cache := by
  induction steps with
  | zero =>
      obtain rfl : prefixSteps = 0 := by omega
      exact hrun
  | succ steps ih =>
      by_cases hsame : prefixSteps = steps + 1
      · subst hsame
        exact hrun
      obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
      rw [Concrete.keyChainWalk] at hmem
      obtain ⟨previous, middleCache, hprevious, _, hmiddleLe⟩ := runsBelow_bind_left hmem
      exact ih (by omega) ⟨beforeCache, middleCache, previous, hprevious, hmiddleLe.trans hafter⟩

section HonestKeygen

variable {parameter : PublicParameter} {secret : LeafIndex → ChainIndex → Digest}
  {initialCache cache : QueryCache HashSpec}
  {result : Digest}

/-- Every subtree runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_treeNode
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret : OracleComp HashSpec _)).run
        initialCache))
    (levels : Nat) (node : MerkleNode) (hlevels : levels ≤ treeHeight)
    (hvalid : TreeSubtreeValid levels node) :
    RunsBelow (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) cache := by
  have hroot : node.val / 2 ^ (treeHeight - levels) = Concrete.rootNode.val := by
    unfold TreeSubtreeValid at hvalid
    change _ = 0
    rw [Nat.div_eq_zero_iff_lt (pow_pos (by omega) _)]
    have hsplit : lifetime = 2 ^ (treeHeight - levels) * 2 ^ levels := by
      rw [← pow_add, Nat.sub_add_cancel hlevels]
      rfl
    have hbound := hvalid.trans_eq hsplit
    have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
    nlinarith
  exact RunsBelow.treeNode_subtree parameter secret levels node cache treeHeight
    Concrete.rootNode le_rfl treeSubtreeValid_rootNode hlevels hroot
    (honestKeygen_runsBelow_rootTree parameter secret initialCache cache result hmem)

/-- Every chain walk from its start runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_chainWalk
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret : OracleComp HashSpec _)).run
        initialCache))
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    RunsBelow (Concrete.chainWalk parameter leafIndex chain 0 steps (secret leafIndex chain) :
      OracleComp HashSpec Digest) cache := by
  obtain ⟨beforeCache, afterCache, leaf, hleaf, hafter⟩ :=
    honestKeygen_runsBelow_treeNode hmem 0 leafIndex (by omega) (by
      have := leafIndex.isLt
      simp only [TreeSubtreeValid, pow_zero, mul_one]
      omega)
  rw [Concrete.treeNode_zero_eq, Concrete.leafAt] at hleaf
  obtain ⟨endpoints, endpointsCache, hendpoints, _, hendpointsLe⟩ := runsBelow_bind_left hleaf
  unfold Concrete.oneTimePublicKey at hendpoints
  rw [← Concrete.keyChainWalk_eq_chainWalk]
  refine RunsBelow.keyChainWalk_prefix steps hsteps ?_
  rw [Concrete.keyChainWalk_eq_chainWalk]
  exact (runsBelow_sequenceFin _ chain beforeCache endpointsCache endpoints hendpoints).mono
    (hendpointsLe.trans hafter)

end HonestKeygen

end leanXmss.Security.Concrete.CacheReplay
end

end
