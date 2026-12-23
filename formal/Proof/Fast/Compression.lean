module

public import Fast.Compression
public import Proof.Fast.Nodes
public import HashSigTools.Proof.Compression

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem compress_eq (P : Bytes) (leaf : Nat) (nodes : List Node) :
    writeNode (compress P leaf nodes) =
      Gen.th (M := Id) keccak P (adrs WOTS_PK leaf) (nodes.flatMap writeNode) := by
  have : compress P leaf nodes = hashNode (P ++ adrs WOTS_PK leaf ++ nodes.flatMap writeNode) := by
    unfold compress hashNode
    rw [Compression.digest_eq]
    rfl
  rw [this]
  exact hashNode_eq P _ _

end leanXMSS.Fast
