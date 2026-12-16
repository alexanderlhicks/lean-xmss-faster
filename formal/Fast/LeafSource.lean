module

public import Fast.LeafBatch
public import Fast.Chains3
public import HashSigTools.Fast.LeafInput
public import HashSigTools.Fast.Tree8

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

def leafBlocks3 (chain pk : Nat → Packed) (leaf : Nat) (states : Blocks 9) : Blocks 9 :=
  leafBlocksUsing (Chains3.endpoints (chain leaf)) (pk leaf) states

def packedBatch (t : Templates) (leaves : Eight Nat) : Eight Node :=
  let states := squeeze8 9 (Eight.permute8 (leaves.map (withLeaf t.prf)))
  let chain := withLeaf t.chain
  let pk := withLeaf t.pk
  compress8 (Eight.zipWith (leafBlocks3 chain pk) leaves states)

/-- Share three domain-separated templates across the tree or key-generation
chunk. Multi-block PRF inputs retain the general sponge path. -/
@[inline] def withBatch {α : Type} (P S : Bytes)
    (use : (Eight Nat → Eight Node) → α) : α :=
  if P.length = N ∧ 40 + S.length < Keccak.rate then
    let prf := shakeBlock (P ++ adrs WOTS_PRF 0 ++ S)
    let chain := chainHeader P 0
    let pk := readHeader (P ++ adrs WOTS_PK 0)
    use (packedBatch ⟨prf, chain, pk⟩)
  else use (run8 P S)

def treeSource (P S : Bytes) (first : Nat) : Tree8.Source :=
  withBatch P S fun batch ↦ .leaves (fun i ↦ batch (Tree8.indices i)) first

def generateTree (P S : Bytes) (first count : Nat) : List Node :=
  withBatch P S fun batch ↦
    mapBatches batch (generate8 P S) (List.range' first count)

end leanXMSS.Fast.LeafBatch
