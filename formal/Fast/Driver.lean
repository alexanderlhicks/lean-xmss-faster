module

public import Fast.Search
public import Fast.VerifyPath
public import Fast.VerifyCompression
public import Fast.BlockTree

@[expose] public section

namespace leanXMSS.Fast

open Spec

/-- Unpack one digest byte in the most-significant-digit-first order of WOTS+C. -/
@[inline] def prependDigits (b : UInt8) (tail : List Nat) : List Nat :=
  ((b >>> 6) % 4).toNat :: ((b >>> 4) % 4).toNat :: ((b >>> 2) % 4).toNat :: (b % 4).toNat :: tail

def wordDigits (w : UInt64) (tail : List Nat) : List Nat :=
  prependDigits w.toUInt8 <| prependDigits (w >>> 8).toUInt8 <|
  prependDigits (w >>> 16).toUInt8 <| prependDigits (w >>> 24).toUInt8 <|
  prependDigits (w >>> 32).toUInt8 <| prependDigits (w >>> 40).toUInt8 <|
  prependDigits (w >>> 48).toUInt8 <| prependDigits (w >>> 56).toUInt8 tail

def digestDigits (d : Keccak.Digest256) : List Nat :=
  wordDigits d[0] <| wordDigits d[1] <|
    prependDigits d[2].toUInt8 (prependDigits (d[2] >>> 8).toUInt8 [])

/-- The first 72 digits occupy two full lanes and the first two bytes
of the third. Bits 3–5 of twice the index select the byte in the lane.
Reverse the four two-bit positions within that byte for WOTS+C. -/
@[inline] def digestDigit (d : Keccak.Digest256) (i : Nat) : Nat :=
  let w := if i < 32 then d[0] else if i < 64 then d[1] else d[2]
  let b := (w >>> ((i.toUInt64 <<< 1) &&& 56)).toUInt8
  ((b >>> (((i.toUInt8 <<< 1) &&& 6) ^^^ 6)) % 4).toNat

def VerifyCompression.recoveredWithHeaders (sig : ByteArray) (P : Bytes) (index offset : Nat)
    (d : Keccak.Digest256) (chain pk : FastKeccak.Packed) : VerifyCompression.Input × Nat :=
  if h : offset + (V / 2) * 36 ≤ sig.size ∧ offset + (V / 2) * 36 ≤ USize.size then
    let digit := digestDigit d
    let g := Signature.readPairsWith digit Nat.succ sig (V / 2) 0 0 offset h.1 h.2
    let input := VerifyCompression.blocksWith digit Nat.succ 0 pk
      (Recover.run chain 0 g.zero) (Recover.run chain 1 g.one) (Recover.run chain 2 g.two) g.done
    (input, g.path)
  else VerifyCompression.recoveredBuffer sig P index offset (digestDigits d)

/-- Reuse the digest for grouping and for selecting each recovered endpoint.
Unusual seed lengths and truncated buffers retain the list reader. -/
def VerifyCompression.recoveredDigest (sig : ByteArray) (P : Bytes) (index offset : Nat)
    (d : Keccak.Digest256) : VerifyCompression.Input × Nat :=
  if P.length = N then
    VerifyCompression.recoveredWithHeaders sig P index offset d
      (verifyHeader P CHAIN index) (verifyHeader P WOTS_PK index)
  else VerifyCompression.recoveredBuffer sig P index offset (digestDigits d)

/-- Two remaining randomizer bytes share a lane with the public seed. -/
@[inline] def joinSeed (a b : UInt8) : Bytes → UInt64 × Bytes
  | c :: d :: e :: f :: g :: h :: rest =>
    (a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
      (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56), rest)
  | p => FastKeccak.popWord (a :: b :: p)

/-- Finish one little-endian lane from the end of one field and the
start of the next. The fixed layout uses two, four or six tail bytes. -/
def joinWord (tail next : Bytes) : UInt64 × Bytes :=
  match tail, next with
  | [a, b], p => joinSeed a b p
  | [a, b, c, d], e :: f :: g :: h :: rest
  | [a, b, c, d, e, f], g :: h :: rest =>
    (a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
      (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56), rest)
  | xs, ys => FastKeccak.popWord (xs ++ ys)

open FastKeccak in
@[inline] def finishMessageTail (w0 w1 w2 w3 w4 w5 w6 : UInt64) (f : Bytes) (e : Nat) (m : Bytes) :
    Packed :=
  let (w7, f) := popWord f
  let (w8, f) := popWord f
  let (w9, f) := popWord f
  let (w10, msg) := joinWord f m
  let (w11, msg) := popWord msg
  let (w12, msg) := popWord msg
  let (w13, msg) := popWord msg
  let (w14, _) := joinWord msg [(e >>> 24).toUInt8, (e >>> 16).toUInt8]
  let w15 := (e >>> 8).toUInt8.toUInt64 ||| (e.toUInt8.toUInt64 <<< 8) ||| 0x10000
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
    0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩

open FastKeccak in
/-- Finish the message block after the randomizer and six public seed bytes. -/
@[inline] def finishMessageBlock (w0 w1 w2 : UInt64) (p root : Bytes) (e : Nat) (m : Bytes) : Packed :=
  let (w3, p) := popWord p
  let (w4, t) := joinWord p root
  let (w5, t) := popWord t
  let (w6, f) := joinWord t FRAME
  finishMessageTail w0 w1 w2 w3 w4 w5 w6 f e m

open FastKeccak in
/-- The low half of lane 4 holds the last four seed bytes. -/
@[inline] def finishPackedRoot (w0 w1 w2 w3 low : UInt64) (root : Node) (e : Nat) (m : Bytes) :
    Packed :=
  let w4 := low ||| (root.lo <<< 32)
  let w5 := (root.lo >>> 32) ||| (root.mid <<< 32)
  let w6 := (root.mid >>> 32) ||| (root.hi.toUInt64 <<< 32) ||| ((0x1a00 : UInt64) <<< 48)
  finishMessageTail w0 w1 w2 w3 w4 w5 w6 (FRAME.drop 2) e m

open FastKeccak in
/-- The root starts at byte 36. Split its two full words across lane
boundaries and end lane 6 with the first two frame bytes (00 1a). -/
@[inline] def finishRootBlock (w0 w1 w2 : UInt64) (p : Bytes) (root : Node) (e : Nat) (m : Bytes) :
    Packed :=
  let (w3, tail) := popWord p
  match tail with
  | [a, b, c, d] =>
    let low := a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24)
    finishPackedRoot w0 w1 w2 w3 low root e m
  | _ => finishMessageBlock w0 w1 w2 p (writeNode root) e m

open FastKeccak in
/-- Pack the 122-byte digest input in order. Read fields directly
from their lists, including unaligned boundaries and the index. -/
def messageBlock (P root : Bytes) (e : Nat) (m R : Bytes) : Packed :=
  let (w0, r) := popWord R
  let (w1, r) := popWord r
  let (w2, p) := joinWord r P
  finishMessageBlock w0 w1 w2 p root e m

@[inline] def messageBlockBufferWith {α : Type}
    (finish : UInt64 → UInt64 → UInt64 → Bytes → α → Nat → Bytes → FastKeccak.Packed)
    (P : Bytes) (root : α) (e : Nat) (m : Bytes) (sig : @& ByteArray)
    (h : 18 ≤ sig.size) : FastKeccak.Packed :=
  let r := Signature.packNode fun j ↦ (sig[j.val]'(by omega)).toUInt64
  let (w2, p) := joinSeed (sig[16]'(by omega)) (sig[17]'(by omega)) P
  finish r.lo r.mid w2 p root e m

abbrev messageBlockBuffer := messageBlockBufferWith finishMessageBlock

open FastKeccak in
def messageDigest (P root : Bytes) (e : Nat) (m R : Bytes) : Keccak.Digest256 :=
  if R.length = N ∧ P.length = N ∧ root.length = N ∧ FRAME.length = 28 ∧ m.length = MSG_LEN then
    packedDigest (permute (messageBlock P root e m R))
  else keccak256Short (R ++ (P ++ (root ++ (FRAME ++ (m ++ be 4 e)))))

open FastKeccak in
/-- Hash the randomizer in place. The general path also accepts short buffers
and nonstandard field lengths, with the same prefix as the list reader. -/
def messageDigestBuffer (P root : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) : Keccak.Digest256 :=
  if h : 18 ≤ sig.size ∧ P.length = N ∧ root.length = N ∧ FRAME.length = 28 ∧ m.length = MSG_LEN then
    packedDigest (permute (messageBlockBuffer P root e m sig h.1))
  else messageDigest P root e m (sig.extract 0 N).data.toList

open FastKeccak in
def messageDigestRoot (P : Bytes) (root : Node) (e : Nat) (m : Bytes) (sig : ByteArray) :
    Keccak.Digest256 :=
  if h : 18 ≤ sig.size ∧ P.length = N ∧ FRAME.length = 28 ∧ m.length = MSG_LEN then
    packedDigest (permute (messageBlockBufferWith finishRootBlock P root e m sig h.1))
  else messageDigestBuffer P (writeNode root) e m sig

open FastKeccak in
/-- The seed begins at byte 18. Its first six bytes follow the randomizer
in lane 2, the next eight fill lane 3 and the last four precede the root. -/
@[inline] def messageBlockSeed (seed : VerifySeed) (root : Node) (e : Nat) (m : Bytes)
    (sig : @& ByteArray) (h : 18 ≤ sig.size) : Packed :=
  let r := Signature.packNode fun j ↦ (sig[j.val]'(by omega)).toUInt64
  let w2 := (sig[16]'(by omega)).toUInt64 ||| ((sig[17]'(by omega)).toUInt64 <<< 8) ||| (seed.lo <<< 16)
  let w3 := (seed.lo >>> 48) ||| (seed.mid <<< 16)
  let low := (seed.mid >>> 48) ||| (seed.tail <<< 16)
  finishPackedRoot r.lo r.mid w2 w3 low root e m

open FastKeccak in
/-- Fixed-size digest for the validated verification request. -/
def messageDigestSeed (seed : VerifySeed) (root : Node) (e : Nat) (m : Bytes)
    (sig : ByteArray) (h : 18 ≤ sig.size) : Keccak.Digest256 :=
  packedDigest (permute (messageBlockSeed seed root e m sig h))

def digits (P root : Bytes) (e : Nat) (m R : Bytes) : List Nat :=
  digestDigits (messageDigest P root e m R)

/-- Reject the wrong digit sum before starting any chains. -/
@[inline] def checkWeight (d : Keccak.Digest256) : Option Keccak.Digest256 :=
  if laneWeight d[0] d[1] d[2] ≠ T then none else some d

@[inline] def checkedDigest (P root : Bytes) (e : Nat) (m R : Bytes) : Option Keccak.Digest256 :=
  checkWeight (messageDigest P root e m R)

def checkedDigits (P root : Bytes) (e : Nat) (m R : Bytes) : Option (List Nat) :=
  (checkedDigest P root e m R).map digestDigits

/-- Test the exact size without traversing an oversized suffix. Most
iterations only inspect the list constructors of one eight-byte group. -/
def hasBytes (n : Nat) (xs : @& Bytes) : Bool :=
  match xs with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    if n < 8 then false else hasBytes (n - 8) rest
  | tail => decide (tail.length = n)

/-- Share input checks and WOTS recovery between individual and batched checks.
The continuation receives the expected root, public seed, recovery result and path cursor. -/
@[inline] def verifyPartsUsing {α β γ : Type} (pop : α → Node × α)
    (recover : (α → Node × α) → Bytes → Nat → α → List Nat → γ × α)
    (pk : Bytes) (e : Nat) (m R : Bytes) (data : α) (reject : β)
    (finish : Bytes → Bytes → γ → α → β) : β :=
  let root := pk.take N
  let P := pk.drop N
  match checkedDigits P root e m R with
  | none => reject
  | some ds =>
    let (leaf, siblings) := recover pop P e data ds
    finish root P leaf siblings

abbrev verifyPartsWith {α β : Type} (pop : α → Node × α) :=
  verifyPartsUsing (β := β) pop endpointsAndPathWith

@[inline] def sameNode (value root : Node) : Bool :=
  value.lo == root.lo && value.mid == root.mid && value.hi == root.hi

/-- Compare the three parts of a root without serializing the computed node.
Check the length before decoding because the node reader zero-fills short inputs. -/
def matchesRoot (value : Node) (expected : Bytes) : Bool :=
  if hasBytes N expected then
    sameNode value (popNode expected).1
  else false

@[inline] def checkPrepared {α : Type} (pop : α → Node × α) (e : Nat)
    (root P : Bytes) (input : VerifyCompression.Input) (siblings : α) : Bool :=
  let value := VerifyCompression.digest input
  matchesRoot (climbPath pop (verifyHeader P TREE 0) H 0 e value siblings) root

@[inline] def checkBuffer (sig : ByteArray) (e : Nat)
    (root P : Bytes) (input : VerifyCompression.Input) (siblings : Nat) : Bool :=
  let value := VerifyCompression.digest input
  matchesRoot (climbBuffer sig (verifyHeader P TREE 0) H 0 e value siblings) root

@[inline] def checkTree (sig : ByteArray) (e : Nat)
    (root : Node) (tree : FastKeccak.Packed) (input : VerifyCompression.Input) (siblings : Nat) : Bool :=
  let value := VerifyCompression.digest input
  sameNode (climbBuffer sig tree H 0 e value siblings) root

@[inline] def checkPackedRoot (sig : ByteArray) (e : Nat)
    (root : Node) (P : Bytes) (input : VerifyCompression.Input) (siblings : Nat) : Bool :=
  checkTree sig e root (verifyHeader P TREE 0) input siblings

@[inline] def checkRoot {α : Type} (pop : α → Node × α) (e : Nat)
    (root P : Bytes) (ends : List Node) (siblings : α) : Bool :=
  checkPrepared pop e root P (VerifyCompression.prepare P e ends) siblings

@[inline] def verifyParts {α : Type} (pop : α → Node × α)
    (pk : Bytes) (e : Nat) (m R : Bytes) (data : α) : Bool :=
  verifyPartsUsing pop VerifyCompression.recovered pk e m R data false (checkPrepared pop e)

def verify (pk : Bytes) (e : Nat) (m sig : Bytes) : Bool :=
  if hasBytes (2 * N) pk ≠ true ∨ 2 ^ H ≤ e ∨ hasBytes MSG_LEN m ≠ true ∨ hasBytes SIG sig ≠ true then
    false
  else verifyParts popNode pk e m (sig.take N) (sig.drop N)

@[inline] def verifyRequest {β : Type} (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray)
    (reject : β) (accept : 18 ≤ sig.size → β) : β :=
  if h : hasBytes (2 * N) pk ≠ true ∨ 2 ^ H ≤ e ∨ hasBytes MSG_LEN m ≠ true ∨ sig.size ≠ SIG then
    reject
  else
    have hs : sig.size = SIG := Decidable.byContradiction fun hn ↦ h (.inr (.inr (.inr hn)))
    accept (hs.symm ▸ (by decide : 18 ≤ SIG))

@[inline] def verifyAfterDigest {α β : Type} (decode : Bytes → α × Bytes)
    (digest : Bytes → α → Nat → Bytes → ByteArray → Keccak.Digest256)
    (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray)
    (reject : β) (accept : α → Bytes → Keccak.Digest256 → β) : β :=
  verifyRequest pk e m sig reject fun _ ↦
    let (root, P) := decode pk
    match checkWeight (digest P root e m sig) with
    | none => reject
    | some d => accept root P d

@[inline] def verifyWithKey {α β γ : Type} (decode : Bytes → α × Bytes)
    (digest : Bytes → α → Nat → Bytes → ByteArray → Keccak.Digest256)
    (recover : Bytes → Nat → Nat → Keccak.Digest256 → γ × Nat)
    (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray)
    (reject : β) (finish : α → Bytes → γ → Nat → β) : β :=
  verifyAfterDigest decode digest pk e m sig reject fun root P d ↦
    let (input, offset) := recover P e N d
    finish root P input offset

abbrev verifyBufferDigestWith {β γ : Type} :=
  verifyWithKey (β := β) (γ := γ) (fun pk ↦ (pk.take N, pk.drop N))

abbrev verifyBufferDigest {β γ : Type} :=
  verifyBufferDigestWith (β := β) (γ := γ) messageDigestBuffer

@[inline] def verifyBufferUsing {β γ : Type}
    (recover : (Nat → Node × Nat) → Bytes → Nat → Nat → List Nat → γ × Nat)
    (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray)
    (reject : β) (finish : Bytes → Bytes → γ → Nat → β) : β :=
  verifyBufferDigest (fun P index offset d ↦ recover (Signature.pop sig) P index offset (digestDigits d))
    pk e m sig reject finish

abbrev verifyBufferWith {β : Type} := verifyBufferUsing (β := β) endpointsAndPathWith

@[inline] def verifyBufferPrepared {β : Type} (pk : Bytes) (e : Nat) (m : Bytes)
    (sig : ByteArray) (reject : β) (finish : Bytes → Bytes → VerifyCompression.Input → Nat → β) : β :=
  verifyBufferDigest (VerifyCompression.recoveredDigest sig) pk e m sig reject finish

/-- Decode the root once and keep it packed through the final comparison.
The unread suffix of the public key is the seed. -/
@[inline] def verifyPacked {β : Type} (pk : Bytes) (e : Nat) (m : Bytes)
    (sig : ByteArray) (reject : β) (finish : Node → Bytes → VerifyCompression.Input → Nat → β) : β :=
  verifyWithKey popNode messageDigestRoot (VerifyCompression.recoveredDigest sig) pk e m sig reject finish

/-- Use one seed for the digest and the three verification headers.
Build the headers only if the digest passes the weight check. -/
@[inline] def verifyHeaders {β : Type} (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray)
    (reject : β) (finish : Node → (P : Bytes) → (tree : FastKeccak.Packed) →
      tree = verifyHeader P TREE 0 → VerifyCompression.Input → Nat → β) : β :=
  verifyRequest pk e m sig reject fun h ↦
    let (root, P) := popNode pk
    let seed := readPackedSeed P
    match checkWeight (messageDigestSeed seed root e m sig h) with
    | none => reject
    | some d =>
      if hp : P.length = N then
        let (input, offset) := VerifyCompression.recoveredWithHeaders sig P e N d
          (seed.header CHAIN e) (seed.header WOTS_PK e)
        finish root P (seed.header TREE 0) (by unfold verifyHeader; rw [ite_eq_left hp, ← readPackedSeed_eq]) input offset
      else reject

/-- Use the 18-byte randomizer in the digest and read all 104 nodes
directly from the caller's signature buffer. -/
def verifyBuffer (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) : Bool :=
  verifyHeaders pk e m sig false fun root _ tree _ ↦ checkTree sig e root tree

/-- Keep the lower tree packed until the caller selects a sibling or retains
an upper level. Nonstandard public seed lengths use the byte-oriented fallback. -/
abbrev TreeLevels := Sum (List (Array Node)) (List (List Bytes))

def TreeLevels.read (tree : TreeLevels) (z i : Nat) : Bytes :=
  match tree with
  | .inl nodes => nodeAt nodes z i
  | .inr nodes => (nodes.getD z []).getD i []

def TreeLevels.upper (tree : TreeLevels) (cached : Nat) : List (List Bytes) :=
  match tree with
  | .inl nodes => (nodes.drop cached).map fun level ↦ level.toList.map writeNode
  | .inr nodes => nodes.drop cached

def packedLevels (P S : Bytes) (first count height : Nat) : List (Array Node) :=
  if count = 2 ^ CACHED ∧ height = CACHED then BlockTree.full P S first
  else merkleNodes (FastKeccak.singleInit (treePrefix P).toArray) first height
    (LeafBatch.generateTree P S first count).toArray

/-- Tree levels, with the index of the first leaf carried through to the parent addresses. -/
def levels (P S : Bytes) (first count height : Nat) : TreeLevels :=
  if P.length = N then .inl (packedLevels P S first count height)
  else
    let leaves := LeafBatch.generate P S first count
    .inr (Id.run (Gen.merkle (treeNode P) first height (leaves.map writeNode)))

/-- Parallelize the complete trees of height ten or more. Preserve the general length and height fallbacks. -/
def levelsWith (parallel : Bool) (P S : Bytes) (first count height : Nat) : TreeLevels :=
  if parallel ∧ P.length = N ∧ CACHED ≤ height ∧ count = 2 ^ height then
    .inl (BlockTree.parallel P S first (height - 5))
  else levels P S first count height

def keygenUsing (parallel : Bool) (count height cached : Nat) (S : Bytes) : Bytes × SecretKey :=
  let material := shakeRead (Gen.keysInput S) .keys
  let P := material.take N
  let prf := material.drop N
  let tree := levelsWith parallel P S 0 count height
  let root := tree.read height 0
  (root ++ P, ⟨S, P, prf, root, tree.upper cached⟩)

def keygenWith (count height cached : Nat) (S : Bytes) : Bytes × SecretKey :=
  keygenUsing false count height cached S

def keygen (S : Bytes) : Bytes × SecretKey :=
  keygenWith (2 ^ H) H CACHED S

def blockStart (cached e : Nat) := e / 2 ^ cached * 2 ^ cached

def pathFrom (cached height : Nat) (sk : SecretKey) (e : Nat)
    (lower : TreeLevels) : List Bytes :=
  let first := blockStart cached e
  (List.range height).map fun z ↦
    if z < cached then lower.read z ((e / 2 ^ z).xor 1 - first / 2 ^ z)
    else (sk.upper.getD (z - cached) []).getD ((e / 2 ^ z).xor 1) []

def pathWith (cached height : Nat) (sk : SecretKey) (e : Nat) : List Bytes :=
  let first := blockStart cached e
  if sk.P.length = N ∧ cached = CACHED then
    let pick := fun z ↦ (e / 2 ^ z).xor 1 - first / 2 ^ z
    let lower := BlockTree.opening sk.P sk.S first pick
    (List.range height).map fun z ↦
      if z < cached then lower.getD z []
      else (sk.upper.getD (z - cached) []).getD ((e / 2 ^ z).xor 1) []
  else pathFrom cached height sk e (levels sk.P sk.S first (2 ^ cached) cached)

abbrev path := pathWith CACHED H

def signatureWithPath (sk : SecretKey) (e : Nat) (R : Bytes) (ds : List Nat)
    (siblings : List Bytes) : Bytes :=
  let starts := Id.run (Gen.wotsSecrets (M := Id) shakeRead sk.P sk.S e)
  let header := chainHeader sk.P e
  let values := starts.zipIdx.map fun (x, i) ↦ chainWith header sk.P e i x 0 (ds.getD i 0)
  R ++ values.flatten ++ siblings.flatten

def signatureBytes (cached height : Nat) (sk : SecretKey) (e : Nat) (R : Bytes) (ds : List Nat) :
    Bytes :=
  signatureWithPath sk e R ds (pathWith cached height sk e)

def sign (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes := do
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then none else do
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (R, ds) ← (randomizerTries sk.P sk.root e m base ATTEMPTS 0).1
    some (signatureBytes CACHED H sk e R ds)

def signTriesWith (limit cached height bound : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) :
    Option Bytes × Nat :=
  if m.length ≠ MSG_LEN ∨ bound ≤ e then (none, 0)
  else
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (found, tries) := randomizerTries sk.P sk.root e m base limit 0
    (found.map fun (R, ds) ↦ signatureBytes cached height sk e R ds, tries)

end leanXMSS.Fast
