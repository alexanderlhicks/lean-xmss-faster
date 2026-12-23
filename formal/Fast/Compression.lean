module

public import Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The 42-byte header leaves 20-byte nodes off lane boundaries, so this hashes the serialized bytes. -/
def compress (P : Bytes) (leaf : Nat) (nodes : List Node) : Node :=
  hashNode (P ++ adrs WOTS_PK leaf ++ nodes.flatMap writeNode)

end leanXMSS.Fast
