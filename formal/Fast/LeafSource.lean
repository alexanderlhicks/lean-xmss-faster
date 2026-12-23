module

public import Fast.LeafBatch
public import HashSigTools.Fast.Tree8

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak

def treeSource (P S : Bytes) (first : Nat) : Tree8.Source :=
  .leaves (fun i ↦ run8 P S (Tree8.indices i)) first

def generateTree (P S : Bytes) (first count : Nat) : List Node :=
  generate P S first count

end leanXMSS.Fast.LeafBatch
