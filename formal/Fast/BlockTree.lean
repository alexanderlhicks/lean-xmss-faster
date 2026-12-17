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

/-- For a signing block each worker gets 32 leaves. Fuse its first two
levels as in the serial builder. Larger keys use the general tree builder. -/
def subtree (P S : Bytes) (header : Packed) (first h : Nat) : List (Array Node) :=
  if h = 5 then
    Tree8.build true (block header first) (fun _ ↦ 0) retain (rows header first 3 2)
      2 0 (LeafBatch.treeSource P S first)
  else
    rows header first h 0 (LeafBatch.generateTree P S first (2^h)).toArray

/-- Launch all subtrees before waiting for any result. The last subtree
is at the head so collection can grow each level from left to right. -/
def schedule (P S : Bytes) (header : Packed) (first h : Nat) :
    Nat → List (Task (List (Array Node)))
  | 0 => []
  | n+1 =>
    let job := Task.spawn fun _ ↦ subtree P S header (first + n * 2^h) h
    job :: schedule P S header first h n

def collect (h : Nat) : List (Task (List (Array Node))) → List (Array Node)
  | [] => List.replicate (h+1) #[]
  | job :: rest => List.zipWith (· ++ ·) (collect h rest) job.get

/-- Schedule all subtrees before running independent work on the caller.
Join every task in address order and finish the top five levels before
returning either result. -/
def parallelWith {α : Type} (P S : Bytes) (first h : Nat) (work : Unit → α) :
    α × List (Array Node) :=
  let header := singleInit (treePrefix P).toArray
  let jobs := schedule P S header first h 32
  let result := work ()
  let low := collect h jobs
  (result, low.dropLast ++ rows header first 5 h (low.getLastD #[]))

def parallel (P S : Bytes) (first h : Nat) : List (Array Node) :=
  (parallelWith P S first h (fun _ ↦ ())).2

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
