module

public import Fast.LeafBatch
public import Fast.VerifyPath

@[expose] public section

namespace leanXMSS.Fast.VerifyCompression

open Spec FastKeccak FastKeccak.Leaf8

/-- Pack eight recovered endpoints into 18 lanes. The caller checks the
total length once, before reading nine consecutive groups. -/
def popGroup : List Node → Packed × List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    (packEndpoints ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩, rest)
  | _ => (pack (Vector.replicate 25 0), [])

/-- The left branch contains the fixed schedule. The right branch
stores a completed digest for the general case. -/
abbrev Input := Sum (Blocks 9) Node

/-- Reuse the key generator's block layout without building a list of 167
boxed words. Preserve general compression for nonstandard inputs. -/
def prepare (P : Bytes) (index : Nat) (ends : List Node) : Input :=
  if P.length = N ∧ ends.length = 72 then
    let (a, r) := popGroup ends
    let (b, r) := popGroup r
    let (c, r) := popGroup r
    let (d, r) := popGroup r
    let (e, r) := popGroup r
    let (f, r) := popGroup r
    let (g, r) := popGroup r
    let (h, r) := popGroup r
    let (i, _) := popGroup r
    .inl (LeafBatch.compressionBlocksWith (verifyHeader P WOTS_PK index) a b c d e f g h i)
  else .inr (compress P index ends)

/-- Keep each recovered group in chain order until its next digit is needed. -/
structure Cursor where
  ds : List Nat
  zero : List Node
  one : List Node
  two : List Node
  done : List Node

/-- Each iteration selects a single endpoint. The continuation takes the four
lists separately so we can reuse the loop variables between endpoints. -/
@[inline] def takeNext {α β : Type} (digit : Nat) (rest : α) (zero one two done : List Node)
    (k : Node → α → List Node → List Node → List Node → List Node → β) : β :=
  let empty : Node := ⟨0, 0, 0⟩
  match digit with
  | 0 => k (zero.headD empty) rest zero.tail one two done
  | 1 => k (one.headD empty) rest zero one.tail two done
  | 2 => k (two.headD empty) rest zero one two.tail done
  | _ => k (done.headD empty) rest zero one two done.tail

/-- Hold seven previous endpoints and shift a packed group into the
schedule every eighth step. After 72 reads all nine groups are filled. -/
@[specialize] def gatherWith {α : Type} (head : α → Nat) (next : α → α) (ds : @& α)
    (zero one two done : @& List Node) (a b c d e f g : @& Node)
    (header p0 p1 p2 p3 p4 p5 p6 p7 p8 : Packed) : Nat → Input
  | 0 => .inl (LeafBatch.compressionBlocksWith header p0 p1 p2 p3 p4 p5 p6 p7 p8)
  | n + 1 =>
    takeNext (head ds) (next ds) zero one two done fun h ds zero one two done ↦
      if n % 8 = 0 then
        let group := packEndpoints ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
        gatherWith head next ds zero one two done b c d e f g h header p1 p2 p3 p4 p5 p6 p7 p8 group n
      else gatherWith head next ds zero one two done b c d e f g h header p0 p1 p2 p3 p4 p5 p6 p7 p8 n

abbrev gather := gatherWith (fun ds : List Nat ↦ ds.headD 0) List.tail

@[inline] def blocksWith {α : Type} (head : α → Nat) (next : α → α) (ds : α)
    (header : Packed) (zero one two done : List Node) : Input :=
  let v : Node := ⟨0, 0, 0⟩
  -- The initial slots are overwritten before use.
  gatherWith head next ds zero one two done v v v v v v v
    header header header header header header header header header header V

def blocks (header : Packed) (s : Cursor) : Input :=
  blocksWith (fun ds : List Nat ↦ ds.headD 0) List.tail s.ds header s.zero s.one s.two s.done

def Cursor.ends (s : Cursor) : List Node :=
  Recover.merge s.ds s.zero s.one s.two s.done

@[inline] def fromGroups {α : Type} (P : Bytes) (index : Nat) (ds : List Nat)
    (g : Recover.Partition α) : Input × α :=
  let header := verifyHeader P CHAIN index
  let s : Cursor := ⟨ds, Recover.run header 0 g.zero, Recover.run header 1 g.one,
    Recover.run header 2 g.two, g.done⟩
  let input := if P.length = N then blocks (verifyHeader P WOTS_PK index) s
    else .inr (compress P index s.ends)
  (input, g.path)

@[specialize] def recovered {α : Type} (pop : α → Node × α)
    (P : Bytes) (index : Nat) (data : α) (ds : List Nat) : Input × α :=
  fromGroups P index ds (Recover.read pop V 0 ds data)

def recoveredBuffer (sig : ByteArray) (P : Bytes) (index offset : Nat) (ds : List Nat) :
    Input × Nat :=
  fromGroups P index ds (Signature.readWots sig offset ds)

def absorb : (n : Nat) → Packed → Blocks n → Packed
  | 0, state, b => permute (xorRate state b)
  | n + 1, state, bs => absorb n (permute (xorRate state bs.1)) bs.2

def digest : Input → Node
  | .inl bs => digestNode (absorb 9 (pack (Vector.replicate 25 0)) bs)
  | .inr v => v

def digest8 (xs : Eight Input) : Eight Node :=
  match xs with
  | ⟨⟨.inl a, .inl b, .inl c, .inl d⟩, ⟨.inl e, .inl f, .inl g, .inl h⟩⟩ =>
    compress8 (n := 9) ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  | rest => rest.map digest

end leanXMSS.Fast.VerifyCompression
