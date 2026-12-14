module

public import Scheme.Core.Shake

@[expose] public section

/-!
# leanXMSS reference

A Merkle tree of height 32 binds the WOTS+C one-time keys. The caller supplies the leaf index
and must use each index at most once per key. The algorithms take Keccak-256 and SHAKE256 as
parameters so the same text serves both the concrete runner and the permutation-oracle model.
-/

namespace leanXMSS.HashSig

/-- The bytes of the longest SHAKE256 read, a one-time key's `72` chain starts: `1296`. -/
def xofBytes : Nat := 18 * 72

/-- What a SHAKE256 call is read to: `P` and `SK.prf`, or the chain starts of a one-time key. -/
inductive XofRead where
  | keys
  | chains
deriving DecidableEq

/-- The bytes read: `18 + 32` and `18 · 72`. -/
def XofRead.bytes : XofRead → Nat
  | .keys => 50
  | .chains => xofBytes

end leanXMSS.HashSig

namespace leanXMSS.Spec

abbrev Bytes := List UInt8

/-! ### Parameters -/

/-- The bytes of a hash value. -/
def N : Nat := 18
/-- WOTS+C: `V` chains of `W` positions, digits of sum `T`. -/
def V : Nat := 72
def W : Nat := 4
def T : Nat := 147
/-- The height of the tree: `2^H` one-time keys, one per leaf index. -/
def H : Nat := 32
/-- The secret key keeps the levels of the tree from `CACHED` up; the signer rebuilds the levels
below, under the signed leaf. -/
def CACHED : Nat := 10
/-- The bytes of a message. -/
def MSG_LEN : Nat := 36
/-- The bytes of a signature: the randomizer, the chain values and the path, 1,890. -/
def SIG : Nat := N + V * N + H * N
/-- The signer's search stops after this many attempts. -/
def ATTEMPTS : Nat := 2 ^ 32

def TAG : Bytes := "leanXMSS".toUTF8.toList
/-- The context of a message, 26 bytes: the parameter set. -/
def CONTEXT : Bytes := "leanXMSS:n18:h32:w4v72T147".toUTF8.toList
/-- FIPS 205's framing of a message under a context: `0x00 ‖ len(CONTEXT) ‖ CONTEXT`. -/
def FRAME : Bytes := [0x00, 0x1a] ++ CONTEXT

/-! ### Address types: 0, 1, 2 and 5 are FIPS 205's -/

def CHAIN : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def WOTS_PRF : Nat := 5
def SURROGATE : Nat := 8
def KEYS : Nat := 9

/-- `x` on `width` bytes, big-endian. -/
def be (width x : Nat) : Bytes :=
  (List.range width).reverse.map fun i ↦ (x / 256 ^ i).toUInt8

/-- The number of a byte string, big-endian. -/
def toNat (x : Bytes) : Nat := x.foldl (fun n byte ↦ 256 * n + byte.toNat) 0

/-- The 22-byte compressed address of FIPS 205 (`ADRSc`, Section 11.2) at layer 0 and tree 0: layer
(1 byte), tree (8), type (1), then the key pair and two words (4 each), big-endian. -/
def adrs (typ : Nat) (keypair word2 word3 : Nat := 0) : Bytes :=
  be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 keypair ++ be 4 word2 ++ be 4 word3

/-- Split into consecutive chunks, keeping a final partial chunk. A zero width leaves a nonempty
list whole. -/
def chunks {α : Type} (xs : List α) (size : Nat) : List (List α) :=
  match xs, size with
  | [], _ => []
  | x :: rest, 0 => [x :: rest]
  | x :: rest, n + 1 => (x :: rest.take n) :: chunks (rest.drop n) (n + 1)
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The secret key: the seed, the public parameter, the randomizer's secret, the root, and the
levels `CACHED` to `H` of the tree, level `CACHED + k` at `upper[k]`. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  upper : List (List Bytes)

end leanXMSS.Spec

namespace leanXMSS.Spec.Gen

open HashSig (XofRead)

/-! ### Hash chains, trees, and the scheme -/

section Algorithms

variable {M : Type → Type} [Monad M] (kh : Bytes → M Bytes) (sh : Bytes → XofRead → M Bytes)

def th (P address x : Bytes) : M Bytes :=
  (·.take N) <$> kh (P ++ address ++ x)

def chain (P : Bytes) (e i : Nat) (value : Bytes) (start stop : Nat) : M Bytes :=
  (List.range' start (stop - start)).foldlM (fun value j ↦ th kh P (adrs CHAIN e i j) value) value

/-- The `V` digits of a digest, two bits each, most significant first in each byte. -/
def digitsOf (d : Bytes) : List Nat :=
  (List.range V).map fun i ↦ (d.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4

/-- The input of the digest of `m` at leaf index `e` under the randomizer `R`. -/
def digestInput (P root : Bytes) (e : Nat) (m R : Bytes) : Bytes :=
  R ++ P ++ root ++ FRAME ++ m ++ be 4 e

def digits (P root : Bytes) (e : Nat) (m R : Bytes) : M (List Nat) := do
  let d ← kh (digestInput P root e m R)
  pure (digitsOf d)

def wotsSecrets (P S : Bytes) (e : Nat) : M (List Bytes) :=
  (chunks · N) <$> sh (P ++ adrs WOTS_PRF e ++ S) .chains

def wotsPk (P S : Bytes) (e : Nat) : M Bytes := do
  let starts ← wotsSecrets sh P S e
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain kh P e i x 0 (W - 1)
  th kh P (adrs WOTS_PK e) ends.flatten

def wotsPkFromSig (P root : Bytes) (e : Nat) (m R values : Bytes) : M (Option Bytes) := do
  let x ← digits kh P root e m R
  if x.sum ≠ T then pure none else do
    let ends ← (chunks values N).zipIdx.mapM fun (value, i) ↦ chain kh P e i value (x.getD i 0) (W - 1)
    some <$> th kh P (adrs WOTS_PK e) ends.flatten

def treeNode (P : Bytes) : Nat → Nat → Bytes → M Bytes :=
  fun z j x ↦ th kh P (adrs TREE 0 z j) x

def merkle (node : Nat → Nat → Bytes → M Bytes) (first : Nat) :
    (height : Nat) → List Bytes → M (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node first height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun j ↦
        node (height + 1) (first / 2 ^ (height + 1) + j) (low.getD (2 * j) [] ++ low.getD (2 * j + 1) [])
      pure (levels ++ [high])

def climb (node : Nat → Nat → Bytes → M Bytes) (value : Bytes) (e : Nat) (path : List Bytes) :
    M Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (e / 2 ^ (z + 1))
      (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-- The input of the SHAKE256 call of the keys. -/
def keysInput (S : Bytes) : Bytes :=
  TAG ++ List.replicate 2 0 ++ be 4 0 ++ be 4 (2 ^ H - 1) ++ adrs KEYS ++ S

/-- Key generation over `n` one-time keys, a tree of height `h`, the levels from `c` up kept (the
scheme's: `2^H`, `H`, `CACHED`). -/
def keygenWith (n h c : Nat) (S : Bytes) : M (Bytes × SecretKey) := do
  let o ← sh (keysInput S) .keys
  let P := o.take N
  let prf := o.drop N
  let leaves ← (List.range n).mapM fun e ↦ wotsPk kh sh P S e
  let levels ← merkle (treeNode kh P) 0 h leaves
  let root := (levels.getD h []).getD 0 []
  pure (root ++ P, ⟨S, P, prf, root, levels.drop c⟩)

def keygen (S : Bytes) : M (Bytes × SecretKey) := keygenWith kh sh (2 ^ H) H CACHED S

/-- The least randomizer `R0 + c`, big-endian modulo `2^(8 N)`, `c` from `c` on, whose digits sum to
`T`, with the digits, in `attempts` tries. -/
def randomizer (P root : Bytes) (e : Nat) (m : Bytes) (R0 : Nat) :
    (attempts c : Nat) → M (Option (Bytes × List Nat))
  | 0, _ => pure none
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits kh P root e m R
      if x.sum = T then pure (some (R, x)) else randomizer P root e m R0 attempts (c + 1)

def randomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (R0 : Nat) :
    (attempts c : Nat) → M (Option (Bytes × List Nat) × Nat)
  | 0, _ => pure (none, 0)
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits kh P root e m R
      if x.sum = T then pure (some (R, x), 1)
      else (fun r ↦ (r.1, r.2 + 1)) <$> randomizerTries P root e m R0 attempts (c + 1)

/-- The path, the levels below `c` rebuilt, in a tree of height `h` (the scheme's: `CACHED`,
`H`). -/
def pathWith (c h : Nat) (sk : SecretKey) (e : Nat) : M (List Bytes) := do
  let first := e / 2 ^ c * 2 ^ c
  let leaves ← (List.range (2 ^ c)).mapM fun j ↦ wotsPk kh sh sk.P sk.S (first + j)
  let lower ← merkle (treeNode kh sk.P) first c leaves
  pure ((List.range h).map fun z ↦
    if z < c then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - c) []).getD ((e / 2 ^ z).xor 1) [])

def path (sk : SecretKey) (e : Nat) : M (List Bytes) := pathWith kh sh CACHED H sk e

/-- The input of `R0`. -/
def prfInput (sk : SecretKey) (e : Nat) (m : Bytes) : Bytes :=
  sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e

/-- Open the chains at the selected digits and attach the authentication path. -/
def signatureBytes (c h : Nat) (sk : SecretKey) (e : Nat) (R : Bytes) (x : List Nat) : M Bytes := do
  let starts ← wotsSecrets sh sk.P sk.S e
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain kh sk.P e i start 0 (x.getD i 0)
  let path ← pathWith kh sh c h sk e
  pure (R ++ values.flatten ++ path.flatten)

/-- The signature of `m` at leaf index `e`: the least randomizer from `R0` on whose digits sum to
`T`, the chains opened at its digits, the path. -/
def sign (sk : SecretKey) (e : Nat) (m : Bytes) : M (Option Bytes) := do
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then pure none else do
    let o ← kh (prfInput sk e m)
    let some (R, x) ← randomizer kh sk.P sk.root e m (toNat (o.take N)) ATTEMPTS 0 | pure none
    some <$> signatureBytes kh sh CACHED H sk e R x

/-- The signer with `A` attempts, the path of `pathWith c h`, leaf indices below `B` (the scheme's:
`ATTEMPTS`, `CACHED`, `H`, `2^H`). -/
def signTriesWith (A c h B : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) : M (Option Bytes × Nat) := do
  if m.length ≠ MSG_LEN ∨ B ≤ e then pure (none, 0) else do
    let o ← kh (prfInput sk e m)
    let r ← randomizerTries kh sk.P sk.root e m (toNat (o.take N)) A 0
    match r with
    | (none, tries) => pure (none, tries)
    | (some (R, x), tries) => do
      let sig ← signatureBytes kh sh c h sk e R x
      pure (some sig, tries)

def signTries (sk : SecretKey) (e : Nat) (m : Bytes) : M (Option Bytes × Nat) :=
  signTriesWith kh sh ATTEMPTS CACHED H (2 ^ H) sk e m

def verify (pk : Bytes) (e : Nat) (m sig : Bytes) : M Bool := do
  if pk.length ≠ 2 * N ∨ 2 ^ H ≤ e ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let root := pk.take N
    let P := pk.drop N
    let some leaf ← wotsPkFromSig kh P root e m (sig.take N) ((sig.drop N).take (V * N))
      | pure false
    let top ← climb (treeNode kh P) leaf e (chunks (sig.drop (N + V * N)) N)
    pure (top == root)

end Algorithms

end leanXMSS.Spec.Gen
