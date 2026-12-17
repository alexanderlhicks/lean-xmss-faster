module

public import Fast.Recover
public import Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The public seed and the root share the 18-byte prefix layout. Read
both full words and the final two bytes without intermediate word pairs. -/
@[inline] def readPrefix {α : Type} (data : @& Bytes) (use : VerifySeed → Bytes → α) : α :=
  match data with
  | a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: n :: o :: p :: q :: r :: rest =>
    let lo := a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
      (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)
    let mid := i.toUInt64 ||| (j.toUInt64 <<< 8) ||| (k.toUInt64 <<< 16) ||| (l.toUInt64 <<< 24) |||
      (m.toUInt64 <<< 32) ||| (n.toUInt64 <<< 40) ||| (o.toUInt64 <<< 48) ||| (p.toUInt64 <<< 56)
    use ⟨lo, mid, q.toUInt64 ||| (r.toUInt64 <<< 8)⟩ rest
  | data => use (readVerifySeed data) (data.drop N)

def readPackedSeed (data : @& Bytes) : VerifySeed :=
  readPrefix data fun seed _ ↦ seed

theorem readPackedSeed_eq (data : Bytes) : readPackedSeed data = readVerifySeed data := by
  unfold readPackedSeed readPrefix
  split <;> rfl

/-- Decode one complete signature node and keep the unread suffix. A short
input follows the general reader's zero-fill convention. -/
def popNode (data : @& Bytes) : Node × Bytes :=
  readPrefix data fun v rest ↦ (⟨v.lo, v.mid, v.tail.toUInt16⟩, rest)

namespace Signature

theorem offset_eq (i : Nat) (h : i + 18 ≤ USize.size) (j : Fin 18) :
    (USize.ofNat i + USize.ofNat j.val).toNat = i + j.val := by
  rw [← USize.ofNat_add]
  exact USize.toNat_ofNat_of_lt (by omega : i + j.val < USize.size)

@[inline] def fullByte (buf : ByteArray) (i : Nat)
    (h : i + 18 ≤ buf.size ∧ i + 18 ≤ USize.size) (j : Fin 18) : UInt64 :=
  (buf.uget (USize.ofNat i + USize.ofNat j.val)
    (by rw [offset_eq i h.2]; omega)).toUInt64

@[inline] def packNode (b : Fin 18 → UInt64) : Node :=
  ⟨b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56),
   b 8 ||| (b 9 <<< 8) ||| (b 10 <<< 16) ||| (b 11 <<< 24) |||
    (b 12 <<< 32) ||| (b 13 <<< 40) ||| (b 14 <<< 48) ||| (b 15 <<< 56),
   (b 16 ||| (b 17 <<< 8)).toUInt16⟩

/-- Check the complete node before using machine-word offsets. Short reads
have the same zero padding as the list reader. -/
def node (buf : @& ByteArray) (i : Nat) : Node :=
  if h : i + 18 ≤ buf.size ∧ i + 18 ≤ USize.size then packNode (fullByte buf i h)
  else readChainValue (buf.data.toList.drop i)

@[inline] def pop (buf : ByteArray) (i : Nat) : Node × Nat := (node buf i, i + N)

/-- Each step consumes two digits and 36 bytes. Prepend the second node
first so that every group stays in increasing chain-address order. -/
@[specialize] def readPairsWith {α : Type} (head : α → Nat) (next : α → α) (buf : @& ByteArray) :
    (n : Nat) → Nat → α → (i : Nat) →
    i + n * 36 ≤ buf.size → i + n * 36 ≤ USize.size → Recover.Partition Nat
  | 0, _, _, i, _, _ => ⟨[], [], [], [], i⟩
  | n + 1, j, ds, i, h, k =>
    let g := readPairsWith head next buf n (j + 2) (next (next ds)) (i + 36) (by omega) (by omega)
    let second := packNode (fullByte buf (i + 18) ⟨by omega, by omega⟩)
    let g := g.prepend (head (next ds)) (j + 1) second
    let first := packNode (fullByte buf i ⟨by omega, by omega⟩)
    g.prepend (head ds) j first

abbrev readPairs := readPairsWith (fun ds : List Nat ↦ ds.headD 0) List.tail

/-- Check the complete WOTS range once. Preserve zero padding for short buffers. -/
def readWots (buf : ByteArray) (i : Nat) (ds : List Nat) : Recover.Partition Nat :=
  if h : i + (V / 2) * 36 ≤ buf.size ∧ i + (V / 2) * 36 ≤ USize.size then
    readPairs buf (V / 2) 0 ds i h.1 h.2
  else Recover.read (pop buf) V 0 ds i

end Signature

@[specialize] def popNodes {α : Type} (pop : α → Node × α) : Nat → α → List Node × α
  | 0, data => ([], data)
  | n + 1, data =>
    let (v, rest) := pop data
    let (vs, path) := popNodes pop n rest
    (v :: vs, path)

/-- The authentication path begins exactly where the last WOTS value ends. -/
@[inline] def endpointsAndPathWith {α : Type} (pop : α → Node × α)
    (P : Bytes) (leaf : Nat) (data : α) (ds : List Nat) : List Node × α :=
  Recover.readEndpoints pop (verifyHeader P CHAIN leaf) V ds data

abbrev endpointsAndPath := endpointsAndPathWith popNode

/-- Indexed step for comparison with the list-based fold. -/
def climbStep (header : Packed) (e : Nat) (node : Node) (entry : Node × Nat) : Node :=
  let (other, z) := entry
  let index := e / 2 ^ (z + 1)
  if e / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node other
  else parentHash header (z + 1) index other node

/-- Consume siblings bottom up. The current index selects the child side.
Its quotient by two is both the parent address and the next index. -/
@[specialize] def climbLoop {α : Type} (pop : α → Node × α) (header : Packed) :
    Nat → Nat → Nat → Node → α → Node
  | 0, _, _, value, _ => value
  | n + 1, z, index, value, path =>
    let (sibling, rest) := pop path
    let parent := index / 2
    let next := if index % 2 = 0 then parentHash header (z + 1) parent value sibling
      else parentHash header (z + 1) parent sibling value
    climbLoop pop header n (z + 1) parent next rest

@[inline] def pathBlock (header : Packed) (height index : Nat) (state : Packed)
    (sibling : Node) : Packed :=
  let template := withHeight header height
  let value := digestNode state
  let parent := index / 2
  if index % 2 = 0 then parentBlock template parent value sibling
  else parentBlock template parent sibling value

/-- Feed the low 18 bytes of each permutation into the next parent.
The header remains fixed. Reconstruct the entire padded input before
every permutation so no other output lanes carry over. -/
@[specialize] def climbPackedUsing {α : Type} (finish : Packed → Packed)
    (pop : α → Node × α) (header : @& Packed) :
    Nat → Nat → Nat → Packed → α → Node
  | 0, _, _, state, _ => digestNode state
  | n + 1, z, index, state, path =>
    let (sibling, rest) := pop path
    let block := pathBlock header (z + 1) index state sibling
    climbPackedUsing finish pop header n (z + 1) (index / 2) (finish block) rest

/-- Only the digest is consumed at the next level. The three-lane output
is never used as an intermediate sponge state. -/
abbrev climbPacked {α : Type} := climbPackedUsing (α := α) permuteThree

@[inline] def climbPath {α : Type} (pop : α → Node × α) (header : Packed)
    (n z index : Nat) (value : Node) (path : α) : Node :=
  let initial := { header with a00 := value.lo, a01 := value.mid, a02 := value.hi.toUInt64 }
  climbPacked pop header n z index initial path

/-- The caller checks the whole range once. The bounds for each 18-byte
read follow by induction, so the loop can inline the loads and use the
sibling words directly when assembling the next parent block. -/
def climbFull (buf : @& ByteArray) (header : @& Packed) :
    (n : Nat) → Nat → Nat → Packed → (i : Nat) →
    i + n * 18 ≤ buf.size → i + n * 18 ≤ USize.size → Node
  | 0, _, _, state, _, _, _ => digestNode state
  | n + 1, z, index, state, i, h, k =>
    let sibling := Signature.packNode (Signature.fullByte buf i ⟨by omega, by omega⟩)
    let block := pathBlock header (z + 1) index state sibling
    climbFull buf header n (z + 1) (index / 2) (permuteThree block) (i + 18) (by omega) (by omega)

/-- Preserve the general reader's zero padding on truncated paths. -/
def climbBuffer (buf : ByteArray) (header : Packed) (n z index : Nat) (value : Node)
    (i : Nat) : Node :=
  let initial := { header with a00 := value.lo, a01 := value.mid, a02 := value.hi.toUInt64 }
  if h : i + n * 18 ≤ buf.size ∧ i + n * 18 ≤ USize.size then
    climbFull buf header n z index initial i h.1 h.2
  else climbPacked (Signature.pop buf) header n z index initial i

@[inline] def climbWith {α : Type} (pop : α → Node × α)
    (P : Bytes) (value : Node) (e : Nat) (path : α) : Bytes :=
  let header := verifyHeader P TREE 0
  writeNode (climbPath pop header H 0 e value path)

abbrev climb := climbWith popNode

end leanXMSS.Fast
