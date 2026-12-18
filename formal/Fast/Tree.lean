module

public import Fast.Nodes
public import HashSigTools.Fast.Chain8

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The public seed and the address (layer and tree zero) through its key-pair word: 34 bytes, the
last two in lane 4. -/
def headerPrefix (P : Bytes) (kind keypair : Nat) : Bytes :=
  P ++ be 1 0 ++ be 8 0 ++ be 1 kind ++ be 4 keypair

/-- The prefix of every tree node's hash input. -/
def treePrefix (P : Bytes) : Bytes :=
  headerPrefix P TREE 0

/-- The height's four big-endian bytes are input bytes 34–37, bits 16–47 of lane 4. -/
@[inline] def heightBits (height : Nat) : UInt64 :=
  let w := height.toUInt32
  ((w >>> 24).toUInt8.toUInt64 <<< 16) ||| ((w >>> 16).toUInt8.toUInt64 <<< 24) |||
    ((w >>> 8).toUInt8.toUInt64 <<< 32) ||| (w.toUInt8.toUInt64 <<< 40)

def withHeight (header : Packed) (height : Nat) : Packed :=
  { header with a04 := header.a04 ||| heightBits height }

/-- The 82-byte parent input followed by Keccak padding. The index fills bytes 38–41 as a chain
step does, the left child bytes 42–61 and the right child bytes 62–81. -/
def parentBlock (template : Packed) (index : Nat) (left right : Node) : Packed :=
  let lh := left.hi &&& 0xFFFFFFFF
  let rh := right.hi &&& 0xFFFFFFFF
  { template with
    a04 := template.a04 ||| Chain20.stepHigh index
    a05 := Chain20.stepLow index ||| (left.lo <<< 16)
    a06 := (left.lo >>> 48) ||| (left.mid <<< 16)
    a07 := (left.mid >>> 48) ||| (lh <<< 16) ||| (right.lo <<< 48)
    a08 := (right.lo >>> 16) ||| (right.mid <<< 48)
    a09 := (right.mid >>> 16) ||| (rh <<< 48)
    a10 := (rh >>> 16) ||| 0x10000
    a16 := 0x8000000000000000 }

def parentHash (header : Packed) (height index : Nat) (left right : Node) : Node :=
  digestNode (permute (parentBlock (withHeight header height) index left right))

/-- Use one eight-way permutation on AVX-512, two four-way ones elsewhere. -/
def hashEight (xs : Eight Packed) : Eight Node :=
  if Chain8.eightChains then (Eight.permute8 xs).map digestNode
  else ⟨(permute4 xs.lo).map digestNode, (permute4 xs.hi).map digestNode⟩

/-- Hash a level in index order without allocating a list of indices.
The final four parents share a permutation. A shorter tail is scalar. -/
@[specialize] def parentRange (input : Nat → Packed) : Nat → Nat → List Node
  | start, n + 8 =>
    let ys := hashEight
      ⟨⟨input start, input (start + 1), input (start + 2), input (start + 3)⟩,
       ⟨input (start + 4), input (start + 5), input (start + 6), input (start + 7)⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (parentRange input (start + 8) n))
  | start, n =>
    mapInFours (fun i ↦ digestNode (permute (input i)))
      (fun is ↦ (permute4 (is.map input)).map digestNode) (List.range' start n)

/-- The child positions are local to the array. Each parent address includes
the block's offset at this height. -/
def parentLevel (template : Packed) (base : Nat) (low : Array Node) : List Node :=
  let input := fun i ↦ parentBlock template (base + i)
    (low.getD (2 * i) ⟨0, 0, 0⟩) (low.getD (2 * i + 1) ⟨0, 0, 0⟩)
  parentRange input 0 (low.size / 2)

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
