module

public import Fast.Search
public import Fast.Signature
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

/-- The 80 digits of the first 20 digest bytes: two full lanes and four bytes of the third. -/
def digestDigits (d : Keccak.Digest256) : List Nat :=
  wordDigits d[0] <| wordDigits d[1] <|
    prependDigits d[2].toUInt8 <| prependDigits (d[2] >>> 8).toUInt8 <|
    prependDigits (d[2] >>> 16).toUInt8 (prependDigits (d[2] >>> 24).toUInt8 [])

/-- The 124-byte digest input fits one block. -/
def messageDigest (P root : Bytes) (e : Nat) (m R : Bytes) : Keccak.Digest256 :=
  FastKeccak.keccak256Short (Gen.digestInput P root e m R)

def digits (P root : Bytes) (e : Nat) (m R : Bytes) : List Nat :=
  digestDigits (messageDigest P root e m R)

/-- Reject the wrong digit sum before starting any chains. -/
@[inline] def checkWeight (d : Keccak.Digest256) : Option Keccak.Digest256 :=
  if laneWeight d[0] d[1] d[2] ≠ T then none else some d

/-- The state left after WOTS recovery. Each path has its own seed, index and expected root. -/
structure PendingPath where
  header : FastKeccak.Packed
  index : Nat
  leaf : Node
  path : List Node
  root : Bytes

@[inline] def PendingPath.finish (w : PendingPath) : Bool :=
  writeNode (climbNodes w.header w.index w.leaf w.path) == w.root

/-- The signature body is read only after the length and digest weight checks. -/
@[inline] def prepareWith (pk m : Bytes) (sizeOK : Bool) (slice : Nat → Nat → Bytes)
    (body : Unit → List Node × List Node) : Option PendingPath :=
  if Signature.hasBytes (2 * N) pk ≠ true ∨ Signature.hasBytes MSG_LEN m ≠ true ∨ sizeOK ≠ true then
    none
  else
    let P := pk.take N
    let root := pk.drop N
    let e := toNat (slice 0 4)
    match checkWeight (messageDigest P root e m (slice 4 N)) with
    | none => none
    | some d =>
      let (values, path) := body ()
      let ends := recoverNodes (chainHeader P e) (digestDigits d) values
      let leaf := VerifyCompression.leaf P e ends
      some ⟨verifyHeader P TREE 0, e, leaf, path, root⟩

@[inline] def verifyWith (pk m : Bytes) (sizeOK : Bool) (slice : Nat → Nat → Bytes)
    (body : Unit → List Node × List Node) : Bool :=
  (prepareWith pk m sizeOK slice body).elim false PendingPath.finish

def verify (pk m sig : Bytes) : Bool :=
  verifyWith pk m (Signature.hasBytes SIG sig) (fun off len ↦ (sig.drop off).take len)
    (fun _ ↦ Signature.listBody sig)

/-- Only the index and randomizer are converted to lists. -/
def verifyBuffer (pk m : Bytes) (sig : ByteArray) : Bool :=
  verifyWith pk m (decide (sig.size = SIG)) (Signature.slice sig) (fun _ ↦ Signature.bufferBody sig)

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

/-- The key pruned to the leaf indices below `2^b`: the tree of height `b`, then the spine of
surrogates up to the root, which costs two hashes a level. -/
def keygenUsing (parallel : Bool) (S : Bytes) (b : Nat) : Bytes × SecretKey :=
  let material := shakeRead (Gen.keysInput S b) .keys
  let P := material.take N
  let prf := material.drop N
  let c := min CACHED b
  let tree := levelsWith parallel P S 0 (2 ^ b) b
  let spine := Id.run (Gen.spine keccak shakeRead P S b (tree.read b 0) (H - b))
  let upper := (tree.upper c).dropLast ++ spine
  let root := (upper.getD (H - c) []).getD 0 []
  (P ++ root, ⟨S, P, prf, root, b, upper⟩)

def keygen (S : Bytes) (b : Nat) : Bytes × SecretKey :=
  keygenUsing false S b

def blockStart (cached e : Nat) := e / 2 ^ cached * 2 ^ cached

def pathFrom (c : Nat) (sk : SecretKey) (e : Nat) (lower : TreeLevels) : List Bytes :=
  let first := blockStart c e
  (List.range H).map fun z ↦
    if z < c then lower.read z ((e / 2 ^ z).xor 1 - first / 2 ^ z)
    else (sk.upper.getD (z - c) []).getD ((e / 2 ^ z).xor 1) []

/-- A full lower block keeps only the selected sibling of each level. -/
def path (sk : SecretKey) (e : Nat) : List Bytes :=
  let c := min CACHED sk.b
  let first := blockStart c e
  if sk.P.length = N ∧ c = CACHED then
    let pick := fun z ↦ (e / 2 ^ z).xor 1 - first / 2 ^ z
    let lower := BlockTree.opening sk.P sk.S first pick
    (List.range H).map fun z ↦
      if z < c then lower.getD z []
      else (sk.upper.getD (z - c) []).getD ((e / 2 ^ z).xor 1) []
  else pathFrom c sk e (levels sk.P sk.S first (2 ^ c) c)

def signatureWithPath (sk : SecretKey) (e : Nat) (R : Bytes) (ds : List Nat)
    (siblings : List Bytes) : Bytes :=
  be 4 e ++ R ++ wotsValues sk.P sk.S e ds ++ siblings.flatten

def sign (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes := do
  if m.length ≠ MSG_LEN ∨ 2 ^ sk.b ≤ e then none else do
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (R, ds) ← (randomizerTries sk.P sk.root e m base ATTEMPTS 0).1
    some (signatureWithPath sk e R ds (path sk e))

def signTriesWith (limit : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes × Nat :=
  if m.length ≠ MSG_LEN ∨ 2 ^ sk.b ≤ e then (none, 0)
  else
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (found, tries) := randomizerTries sk.P sk.root e m base limit 0
    (found.map fun (R, ds) ↦ signatureWithPath sk e R ds (path sk e), tries)

end leanXMSS.Fast
