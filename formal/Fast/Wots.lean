module

public import Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The first 36 bytes of the WOTS chain hash input. The last address word is supplied per step. -/
def chainPrefix (P : Bytes) (leaf chainIndex : Nat) : Bytes :=
  P ++ be 1 0 ++ be 8 0 ++ be 1 CHAIN ++ be 4 leaf ++ be 4 chainIndex

/-- The address ends in lane four. Read only the lanes its prefix occupies. -/
def chainTemplate (P : Bytes) (leaf chainIndex : Nat) : Packed :=
  let bytes := (chainPrefix P leaf chainIndex).toArray
  loadBlock fun offset ↦ if offset < bytes.size then readWord bytes offset else 0

/-- Prepare the fixed portion of the address once and reuse it across the WOTS chain. -/
def chainNodes (P : Bytes) (leaf chainIndex : Nat) (node : Node) (steps : List Nat) : Node :=
  let template := chainTemplate P leaf chainIndex
  steps.foldl (chainStep template) node

/-- The byte-level chain, including the reference behavior for unusual input lengths. -/
def chain (P : Bytes) (leaf chainIndex : Nat)
    (value : Bytes) (start stop : Nat) : Bytes :=
  if P.length = N ∧ value.length = N then
    match List.range' start (stop - start) with
    | [] => value
    | first :: rest => writeNode (chainNodes P leaf chainIndex (readNode value) (first :: rest))
  else
    Gen.chain (M := Id) keccak P leaf chainIndex value start stop

def wotsPkNode (P S : Bytes) (leaf : Nat) : Node :=
  let starts := Id.run (Gen.wotsSecrets (M := Id) shakeRead P S leaf)
  let ends := starts.zipIdx.map fun (x, i) ↦ chain P leaf i x 0 (W - 1)
  hashNode (P ++ adrs WOTS_PK leaf ++ ends.flatten)

end leanXMSS.Fast
