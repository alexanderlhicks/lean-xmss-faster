module

public import Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

def compress (P : Bytes) (leaf : Nat) (nodes : List Node) : Node :=
  let d := Compression.digest (P ++ (adrs WOTS_PK leaf)) nodes
  ⟨d[0], d[1], d[2].toUInt16⟩

end leanXMSS.Fast
