module

public import Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The public seed and the address through its key-pair word, occupying four lanes. -/
def treePrefix (P : Bytes) : Bytes :=
  P ++ be 1 0 ++ be 8 0 ++ be 1 TREE ++ be 4 0

def heightLane (height : Nat) : UInt64 :=
  (height >>> 24).toUInt8.toUInt64 |||
  ((height >>> 16).toUInt8.toUInt64 <<< 8) |||
  ((height >>> 8).toUInt8.toUInt64 <<< 16) |||
  (height.toUInt8.toUInt64 <<< 24)

@[inline] def withHeight (header : Packed) (height : Nat) : Packed :=
  { header with a04 := heightLane height }

/-- The 76-byte parent input followed by Keccak padding. The right child's lanes start
18 bytes after the left child's lanes, so their boundary falls inside lane 7. -/
def parentBlock (template : Packed) (index : Nat) (left right : Node) : Packed :=
  { template with
    a04 := template.a04 ||| counterLane index
    a05 := left.lo
    a06 := left.mid
    a07 := left.hi.toUInt64 ||| (right.lo <<< 16)
    a08 := (right.lo >>> 48) ||| (right.mid <<< 16)
    a09 := (right.mid >>> 48) ||| (right.hi.toUInt64 <<< 16) ||| 0x100000000
    a16 := 0x8000000000000000 }

def parentHash (header : Packed) (height index : Nat) (left right : Node) : Node :=
  digestNode (permute (parentBlock (withHeight header height) index left right))

/-- The child positions are local to the array. Each parent address includes
the block's offset at this height. Incomplete batches use scalar Keccak. -/
def parentLevel (template : Packed) (base : Nat) (low : Array Node) : List Node :=
  let input := fun i ↦ parentBlock template (base + i)
    (low.getD (2 * i) ⟨0, 0, 0⟩) (low.getD (2 * i + 1) ⟨0, 0, 0⟩)
  mapInFours (fun i ↦ digestNode (permute (input i)))
    (fun is ↦ (permute4 (is.map input)).map digestNode) (List.range (low.size / 2))

/-- The levels from leaves to root. Each level gives constant-time access to its packed nodes. -/
def merkleNodes (header : Packed) (first : Nat) : Nat → Array Node → List (Array Node)
  | 0, leaves => [leaves]
  | height + 1, leaves =>
    let levels := merkleNodes header first height leaves
    let high := parentLevel (withHeight header (height + 1)) (first / 2 ^ (height + 1))
      (levels.getLastD #[])
    levels ++ [high.toArray]

def nodeAt (levels : List (Array Node)) (z i : Nat) : Bytes :=
  (((levels.getD z #[])[i]?).map writeNode).getD []

def treeNodeWith (header : Packed) (P : Bytes) (height index : Nat) (children : Bytes) : Bytes :=
  if P.length = N ∧ children.length = 2 * N then
    writeNode (parentHash header height index (readNode (children.take N)) (readNode (children.drop N)))
  else
    Gen.treeNode (M := Id) keccak P height index children

def treeNode (P : Bytes) : Nat → Nat → Bytes → Bytes :=
  treeNodeWith (singleInit (treePrefix P).toArray) P

end leanXMSS.Fast
