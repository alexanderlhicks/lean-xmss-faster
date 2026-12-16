module

public import Fast.Tree
public import Fast.Wots
public import Fast.Search

@[expose] public section

namespace leanXMSS.Fast

open Spec

def digits (P root : Bytes) (e : Nat) (m R : Bytes) : List Nat :=
  Id.run (Gen.digits (M := Id) keccak P root e m R)

def endpoints (P : Bytes) (e : Nat) (values : Bytes) (ds : List Nat) : List Bytes :=
  (chunks values N).zipIdx.map fun (value, i) ↦ chain P e i value (ds.getD i 0) (W - 1)

def leaf (P : Bytes) (e : Nat) (ends : List Bytes) : Bytes :=
  writeNode (hashNode (P ++ adrs WOTS_PK e ++ ends.flatten))

def climb (P value : Bytes) (e : Nat) (path : List Bytes) : Bytes :=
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

def pathWith (cached height : Nat) (sk : SecretKey) (e : Nat) : List Bytes :=
  let first := e / 2 ^ cached * 2 ^ cached
  let lower := levels sk.P sk.S first (2 ^ cached) cached
  (List.range height).map fun z ↦
    if z < cached then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - cached) []).getD ((e / 2 ^ z).xor 1) []

abbrev path := pathWith CACHED H

def signatureBytes (cached height : Nat) (sk : SecretKey) (e : Nat) (R : Bytes) (ds : List Nat) :
    Bytes :=
  let starts := Id.run (Gen.wotsSecrets (M := Id) shakeRead sk.P sk.S e)
  let values := starts.zipIdx.map fun (x, i) ↦ chain sk.P e i x 0 (ds.getD i 0)
  R ++ values.flatten ++ (pathWith cached height sk e).flatten

/-- Count attempts as the loop runs so a large budget needs constant search stack space. With 18-byte
`P` and `root` and a 36-byte message, every try runs on the packed single block (`Fast/Search.lean`);
otherwise the loop hashes the reference's digest input. -/
def randomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    Option (Bytes × List Nat) × Nat :=
  if P.length = N ∧ root.length = N ∧ m.length = MSG_LEN then
    let (found, tries) := searchLoop (searchTemplate P root e m) base limit start 0
    (found.map fun R ↦ (R, digits P root e m R), tries)
  else loop limit start 0
where
  loop : (remaining counter tried : Nat) → Option (Bytes × List Nat) × Nat
  | 0, _, tried => (none, tried)
  | remaining + 1, counter, tried =>
    let R := be N ((base + counter) % 2 ^ (8 * N))
    let ds := digits P root e m R
    if ds.sum = T then (some (R, ds), tried + 1)
    else loop remaining (counter + 1) (tried + 1)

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
