module

public import Fast.Compression
public import HashSigTools.Proof.Compression
public import Proof.Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem compress_eq (P : Bytes) (leaf : Nat) (nodes : List Node) :
    writeNode (compress P leaf nodes) =
      Gen.th (M := Id) keccak P (adrs WOTS_PK leaf) (nodes.flatMap writeNode) := by
  unfold compress
  rw [Compression.digest_eq]
  exact hashNode_eq P (adrs WOTS_PK leaf) _

end leanXMSS.Fast
