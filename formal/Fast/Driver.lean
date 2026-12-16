module

public import Fast.Search
public import Fast.Tree
public import Fast.Wots

@[expose] public section

namespace leanXMSS.Fast

open Spec

def digits (P root : Bytes) (e : Nat) (m R : Bytes) : List Nat :=
  Id.run (Gen.digits (M := Id) keccak P root e m R)

def endpoints (P : Bytes) (e : Nat) (values : Bytes) (ds : List Nat) : List Bytes :=
  let header := chainHeader P e
  (chunks values N).zipIdx.map fun (value, i) ↦ chainWith header P e i value (ds.getD i 0) (W - 1)

def leaf (P : Bytes) (e : Nat) (ends : List Bytes) : Bytes :=
  writeNode (hashNode (P ++ adrs WOTS_PK e ++ ends.flatten))

def climbStep (header : FastKeccak.Packed) (e : Nat) (node : Node) (entry : Bytes × Nat) : Node :=
  let (sibling, z) := entry
  let other := readChainValue sibling
  let index := e / 2 ^ (z + 1)
  if e / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node other
  else parentHash header (z + 1) index other node

/-- Carry the recovered node through the entire path in three lanes. -/
def climb (P value : Bytes) (e : Nat) (path : List Bytes) : Bytes :=
  if P.length = N ∧ value.length = N ∧ path.all (fun sibling ↦ sibling.length == N) then
    match path.zipIdx with
    | [] => value
    | first :: rest =>
      let header := FastKeccak.singleInit (treePrefix P).toArray
      writeNode ((first :: rest).foldl (climbStep header e) (readChainValue value))
  else
    Id.run (Gen.climb (M := Id) (treeNode P) value e path)

def verify (pk : Bytes) (e : Nat) (m sig : Bytes) : Bool := Id.run do
  if pk.length ≠ 2 * N ∨ 2 ^ H ≤ e ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then
    pure false
  else
    let root := pk.take N
    let P := pk.drop N
    let ds := digits P root e m (sig.take N)
    if ds.sum ≠ T then pure false else do
      let ends := endpoints P e ((sig.drop N).take (V * N)) ds
      let siblings := chunks (sig.drop (N + V * N)) N
      pure (climb P (leaf P e ends) e siblings == root)

/-- Tree levels, with the index of the first leaf carried through to the parent addresses. -/
def levels (P S : Bytes) (first count height : Nat) : List (List Bytes) :=
  let leaves := (List.range count).map fun j ↦ wotsPkNode P S (first + j)
  if P.length = N then
    (merkleNodes (treeParent P) first height leaves.toArray).map fun level ↦
      level.toList.map writeNode
  else
    Id.run (Gen.merkle (treeNode P) first height (leaves.map writeNode))

def keygenWith (count height cached : Nat) (S : Bytes) : Bytes × SecretKey :=
  let material := shakeRead (Gen.keysInput S) .keys
  let P := material.take N
  let prf := material.drop N
  let tree := levels P S 0 count height
  let root := (tree.getD height []).getD 0 []
  (root ++ P, ⟨S, P, prf, root, tree.drop cached⟩)

def keygen (S : Bytes) : Bytes × SecretKey :=
  keygenWith (2 ^ H) H CACHED S

def blockStart (cached e : Nat) := e / 2 ^ cached * 2 ^ cached

def pathFrom (cached height : Nat) (sk : SecretKey) (e : Nat)
    (lower : List (List Bytes)) : List Bytes :=
  let first := blockStart cached e
  (List.range height).map fun z ↦
    if z < cached then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - cached) []).getD ((e / 2 ^ z).xor 1) []

def pathWith (cached height : Nat) (sk : SecretKey) (e : Nat) : List Bytes :=
  pathFrom cached height sk e (levels sk.P sk.S (blockStart cached e) (2 ^ cached) cached)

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
