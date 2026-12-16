module

public import Fast.LeafBatch
public import HashSigTools.Fast.LeafInput
public import HashSigTools.Fast.Tree8

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

/-- Pack the padded PRF input once per tree. Only the key-pair index
changes across leaves. Keep the general reader for multi-block inputs. -/
def treeSource (P S : Bytes) (first : Nat) : Tree8.Source :=
  if P.length = N ∧ 40 + S.length < Keccak.rate then
    let zero := shakeBlock (P ++ adrs WOTS_PRF 0 ++ S)
    .leaves (fun i ↦
      let leaves := Tree8.indices i
      let states := squeeze8 9 (Eight.permute8 (leaves.map (withLeaf zero)))
      compress8 (Eight.zipWith (leafBlocks P) leaves states)) first
  else .leaves (fun i ↦ run8 P S (Tree8.indices i)) first

end leanXMSS.Fast.LeafBatch
