module

public import HashSigTools.Fast.Chain8

@[expose] public section

namespace FastKeccak.Tree8

open Chain20

abbrev Batch := Eight Node20
abbrev Block := Nat → Node20 → Node20 → Packed

/-- Only the bottom level invokes the WOTS generator. -/
abbrev Source := Sum ((Nat → Batch) × Nat) (List Batch)

def Source.leaves (generate : Nat → Batch) (start : Nat) : Source := .inl (generate, start)

def next : Source → Batch × Source
  | .inl (f, start) => (f start, .leaves f (start + 8))
  | .inr (x :: xs) => (x, .inr xs)
  | .inr [] =>
    let z : Node20 := ⟨0, 0, 0⟩
    let zs : Four Node20 := ⟨z, z, z, z⟩
    (⟨zs, zs⟩, .inr [])

@[inline] def indices (i : Nat) : Eight Nat :=
  ⟨⟨i, i+1, i+2, i+3⟩, ⟨i+4, i+5, i+6, i+7⟩⟩

@[inline] def prepend (x : Batch) (xs : List Node20) : List Node20 :=
  Chain8.prepend x.lo (Chain8.prepend x.hi xs)

@[inline] def select (v : Batch) : Nat → Node20
  | 0 => v.lo.a
  | 1 => v.lo.b
  | 2 => v.lo.c
  | 3 => v.lo.d
  | 4 => v.hi.a
  | 5 => v.hi.b
  | 6 => v.hi.c
  | _ => v.hi.d

@[inline] def blocks (block : Block) (i : Nat) (v : Batch) : Four Packed :=
  ⟨block i v.lo.a v.lo.b, block (i+1) v.lo.c v.lo.d,
   block (i+2) v.hi.a v.hi.b, block (i+3) v.hi.c v.hi.d⟩

def hash (xs : Eight Packed) : Batch :=
  if Chain8.eightChains then (Eight.permute8 xs).map digestNode
  else ⟨(permute4 xs.lo).map digestNode, (permute4 xs.hi).map digestNode⟩

structure Row where
  parents : List Batch
  kept : List Node20
  sibling : Option Node20

/-- Hash each pair of batches immediately. A retained tree needs all children,
whereas an opening needs only the requested sibling. -/
def reduceRow (keep : Bool) (block : Block) : Nat → Nat → Nat → Source → Row
  | 0, _, _, _ => ⟨[], [], none⟩
  | n+1, i, j, src =>
    let (a, src) := next src
    let (b, src) := next src
    let parents := hash ⟨blocks block i a, blocks block (i+4) b⟩
    let here := if j < 8 then some (select a j)
      else if j < 16 then some (select b (j-8)) else none
    let tail := reduceRow keep block n (i+8) (j-16) src
    ⟨parents :: tail.parents, if keep then prepend a (prepend b tail.kept) else [],
      if j < 16 then here else tail.sibling⟩

/-- Reduce 8 * 2^n leaves to eight nodes. The consumer handles the small
four-way and scalar levels, and chooses what to save from each large row. -/
def build {α : Type} (keep : Bool) (block : Nat → Block) (pick : Nat → Nat)
    (save : List Node20 → Option Node20 → α → α) (finish : Array Node20 → α) :
    Nat → Nat → Source → α
  | 0, _, src => finish (prepend (next src).1 []).toArray
  | n+1, z, src =>
    let row := reduceRow keep (block (z+1)) (2^n) 0 (pick z) src
    save row.kept row.sibling (build keep block pick save finish n (z+1) (.inr row.parents))

end FastKeccak.Tree8
