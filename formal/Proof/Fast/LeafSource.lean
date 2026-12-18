module

public import Fast.LeafSource
public import Proof.Fast.LeafBatch

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak

theorem treeSource_eq (P S : Bytes) (first : Nat) :
    treeSource P S first =
      Tree8.Source.leaves (fun i ↦ run8 P S (Tree8.indices i)) first := rfl

theorem generateTree_eq (P S : Bytes) (first count : Nat) :
    generateTree P S first count = generate P S first count := rfl

end leanXMSS.Fast.LeafBatch
