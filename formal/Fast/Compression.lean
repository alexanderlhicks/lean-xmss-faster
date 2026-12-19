module

public import Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- Absorb the 42-byte header and the nodes lane by lane, without serializing them. -/
def compress (P : Bytes) (leaf : Nat) (nodes : List Node) : Node :=
  let d := Compression.digest (P ++ adrs WOTS_PK leaf) nodes
  ⟨d[0], d[1], d[2] &&& 0xFFFFFFFF⟩

end leanXMSS.Fast
