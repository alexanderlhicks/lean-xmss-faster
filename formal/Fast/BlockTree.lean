module

public import Fast.Tree
public import Fast.LeafSource

@[expose] public section

namespace leanXMSS.Fast.BlockTree

open Spec FastKeccak

/-- Child positions within a block are local, but hash addresses are global. -/
def block (header : Packed) (first z : Nat) : Tree8.Block :=
  let template := withHeight header z
  let base := first / 2 ^ z
  fun i ↦ parentBlock template (base + i)

/-- Finish the small levels starting at height z. -/
def rows (header : Packed) (first : Nat) : Nat → Nat → Array Node → List (Array Node)
  | 0, _, low => [low]
  | h+1, z, low =>
    let high := parentLevel (withHeight header (z+1)) (first / 2 ^ (z+1)) low
    low :: rows header first h (z+1) high.toArray

def retain (low : List Node) (_ : Option Node) (tail : List (Array Node)) : List (Array Node) :=
  low.toArray :: tail

/-- Cached signing and key generation keep all levels of the block. -/
def full (P S : Bytes) (first : Nat) : List (Array Node) :=
  let header := singleInit (treePrefix P).toArray
  Tree8.build true (block header first) (fun _ ↦ 0) retain (rows header first 3 7)
    7 0 (LeafBatch.treeSource P S first)

def path (pick : Nat → Nat) (h z : Nat) (levels : List (Array Node)) : List Bytes :=
  (List.range h).map fun i ↦ nodeAt levels i (pick (i + z))

def save (_ : List Node) (sib : Option Node) (tail : List Bytes) : List Bytes :=
  (sib.map writeNode).getD [] :: tail

/-- Single-use signing keeps only ten siblings. The block root is unused. -/
def opening (P S : Bytes) (first : Nat) (pick : Nat → Nat) : List Bytes :=
  let header := singleInit (treePrefix P).toArray
  Tree8.build false (block header first) pick save
    (fun low ↦ path pick 3 7 (rows header first 2 7 low)) 7 0 (LeafBatch.treeSource P S first)

end leanXMSS.Fast.BlockTree
