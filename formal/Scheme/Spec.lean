module

public import Scheme.Keccak
public import Model.SignatureScheme

@[expose] public section

/-!
# leanXMSS

The scheme, over the model's permutation `π` (Keccak-f[1600]): every hash is Keccak-256, the sponge
of `Scheme/Keccak.lean` over `π`. Keys, messages and signatures are byte strings.

One Merkle tree of height 32 over `2^32` WOTS+C one-time keys: the signer signs with the key at the
leaf index its caller gives, and the caller must never give one leaf index twice.
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model

abbrev Bytes := List UInt8

/-- A computation that calls the permutation. -/
abbrev Perm := OracleComp RandomPermutationOracles

/-! ### Parameters -/

/-- The bytes of a hash value, of the public parameter and of the randomizer. -/
def N : ℕ := 18
/-- An `N`-byte value in a hash input is zero-padded to `PAD` bytes (two 16-byte leanVM cells). -/
def PAD : ℕ := 32
/-- WOTS+C: `V` chains of `W` positions (2-bit digits), digits of sum `T`. -/
def V : ℕ := 72
def W : ℕ := 4
def T : ℕ := 147
/-- The height of the tree: `2^H` one-time keys, one per leaf index. -/
def H : ℕ := 32
/-- The secret key keeps the levels of the tree from `CACHED` up; the signer rebuilds the levels
below, under the signed leaf. -/
def CACHED : ℕ := 10
/-- The bytes of a message. -/
def MSG_LEN : ℕ := 36
/-- The bytes of a signature: the leaf index, the randomizer, the chain values and the path, 1,894. -/
def SIG : ℕ := 4 + N + V * N + H * N
/-- The signer's search stops after this many randomizers. -/
def ATTEMPTS : ℕ := 2 ^ 32

/-- Hashed before the key's seed: `leanXMSS`. -/
def TAG : Bytes := "leanXMSS".toUTF8.toList

/-! ### Address types -/

def PRF : ℕ := 0
def CHAIN : ℕ := 1
def LEAF : ℕ := 2
def NODE : ℕ := 3
def PARAMETER : ℕ := 5
def RANDOMIZER : ℕ := 7
def MESSAGE : ℕ := 12

/-! ### Hashes -/

/-- Keccak-256 over `π`. -/
def keccak256 (data : Bytes) : Perm Bytes :=
  Keccak.digestBytes <$> Keccak.keccak256With queryPermutation data

/-- `x` on `width` bytes, little-endian. -/
def le (width x : ℕ) : Bytes :=
  (List.range width).map fun i ↦ (x / 256 ^ i).toUInt8

/-- The number of a byte string, little-endian. -/
def ofLe (x : Bytes) : ℕ := x.foldr (fun byte n ↦ byte.toNat + 256 * n) 0

def chunks (x : Bytes) (size : ℕ) : List Bytes := x.toChunks size

/-- An `N`-byte value zero-padded to `PAD` bytes. -/
def pad (x : Bytes) : Bytes := x ++ List.replicate (PAD - x.length) 0

/-- The 16-byte address: `lo` (4 bytes), `hi` (3 bytes), the type plus 32 times the chain step (1
byte), then 8 zero bytes, little-endian. -/
def adrs (typ hi lo : ℕ) (step : ℕ := 0) : Bytes :=
  le 4 lo ++ le 3 hi ++ le 1 (typ + 32 * step) ++ List.replicate 8 0

/-- The tweakable hash: Keccak-256 of `pad P ‖ address ‖ x`, its first `N` bytes. -/
def th (P address x : Bytes) : Perm Bytes :=
  (·.take N) <$> keccak256 (pad P ++ address ++ x)

/-! ### The keys' derivations -/

/-- `S`, from which every secret derives: Keccak-256 of `TAG` and the key's seed. -/
def schemeSeed (seed : Bytes) : Perm Bytes := keccak256 (TAG ++ seed)

/-- The public parameter `P`, under the zero parameter: the hash of `S` and the key's first and last
leaf index, `0` and `2^H - 1`. -/
def parameter (S : Bytes) : Perm Bytes :=
  th (List.replicate N 0) (adrs PARAMETER 0 0) (S ++ le 4 0 ++ le 4 (2 ^ H - 1))

/-! ### WOTS+C: the one-time key at leaf index `e` -/

/-- The start of chain `i`. -/
def secret (P S : Bytes) (e i : ℕ) : Perm Bytes := th P (adrs PRF i e) S

/-- Steps `start` to `stop` of chain `i`: the address carries the step, and the chain index, on 16
bytes, follows the padded value. -/
def chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) : Perm Bytes :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ th P (adrs CHAIN 0 e j) (pad value ++ le 16 i)) value

/-- The leaf of the one-time key: the hash of its `V` chain ends, each padded. -/
def leaf (P : Bytes) (e : ℕ) (ends : List Bytes) : Perm Bytes :=
  th P (adrs LEAF 0 e) (ends.flatMap pad)

def wotsPk (P S : Bytes) (e : ℕ) : Perm Bytes := do
  let ends ← (List.range V).mapM fun i ↦ do chain P e i (← secret P S e i) 0 (W - 1)
  leaf P e ends

/-- The digest that key `e` signs: the hash of the message and the padded randomizer. -/
def digest (P : Bytes) (e : ℕ) (m R : Bytes) : Perm Bytes :=
  th P (adrs MESSAGE 0 e) (m ++ pad R)

/-- The `V` digits of a digest, two bits each, little-endian. -/
def digits (d : Bytes) : List ℕ :=
  (List.range V).map fun i ↦ (d.getD (i / 4) 0).toNat / 4 ^ (i % 4) % 4

/-! ### The tree -/

/-- Node `j` of level `z` from its two children, each padded. -/
def node (P : Bytes) (z j : ℕ) (left right : Bytes) : Perm Bytes :=
  th P (adrs NODE z j) (pad left ++ pad right)

/-- The levels `0` to `height` above `leaves`, the leaves from index `first` on, a multiple of
`2^height`: level `z` holds the nodes from `first / 2^z` on. -/
def merkle (P : Bytes) (first : ℕ) : (height : ℕ) → List Bytes → Perm (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle P first height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun j ↦
        node P (height + 1) (first / 2 ^ (height + 1) + j) (low.getD (2 * j) [])
          (low.getD (2 * j + 1) [])
      pure (levels ++ [high])

/-- The root from the leaf at index `e` and its siblings. -/
def climb (P value : Bytes) (e : ℕ) (path : List Bytes) : Perm Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    if e / 2 ^ z % 2 = 0 then node P (z + 1) (e / 2 ^ (z + 1)) value sibling
    else node P (z + 1) (e / 2 ^ (z + 1)) sibling value) value

/-! ### Key generation, signing, verification -/

/-- The secret key: `S`, the public parameter, the root, and the levels `CACHED` to `H` of the tree,
level `CACHED + k` at `upper[k]`. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  root : Bytes
  upper : List (List Bytes)

/-- The key of the seed: the public key is `root ‖ P`. Every one of the `2^H` one-time keys is
hashed. -/
def keygen (seed : Bytes) : Perm (Bytes × SecretKey) := do
  let S ← schemeSeed seed
  let P ← parameter S
  let leaves ← (List.range (2 ^ H)).mapM fun e ↦ wotsPk P S e
  let levels ← merkle P 0 H leaves
  let root := (levels.getD H []).getD 0 []
  pure (root ++ P, ⟨S, P, root, levels.drop CACHED⟩)

/-- The least randomizer `R0 + c`, little-endian modulo `2^(8 N)`, `c` from `c` on, whose digest has
digits of sum `T`, with the digits, in `attempts` tries. -/
def search (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) : (attempts c : ℕ) → Perm (Option (Bytes × List ℕ))
  | 0, _ => pure none
  | attempts + 1, c => do
      let R := le N ((R0 + c) % 2 ^ (8 * N))
      let x := digits (← digest P e m R)
      if x.sum = T then pure (some (R, x)) else search P e m R0 attempts (c + 1)

/-- The path of leaf `e`: the levels below `CACHED` rebuilt from the `2^CACHED` one-time keys under
the node of level `CACHED` above `e`, the levels from `CACHED` up read from the key. -/
def path (sk : SecretKey) (e : ℕ) : Perm (List Bytes) := do
  let first := e / 2 ^ CACHED * 2 ^ CACHED
  let leaves ← (List.range (2 ^ CACHED)).mapM fun j ↦ wotsPk sk.P sk.S (first + j)
  let lower ← merkle sk.P first CACHED leaves
  pure ((List.range H).map fun z ↦
    if z < CACHED then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - CACHED) []).getD ((e / 2 ^ z).xor 1) [])

/-- The signature of `m` at leaf index `e`: the least randomizer from `R0` on whose digest has digits
of sum `T`, the chains opened at its digits, the path. -/
def sign (sk : SecretKey) (e : ℕ) (m : Bytes) : Perm (Option Bytes) := do
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then pure none else do
    let R0 ← ofLe <$> th sk.P (adrs RANDOMIZER 0 e) (sk.S ++ m)
    let some (R, x) ← search sk.P e m R0 ATTEMPTS 0 | pure none
    let values ← (List.range V).mapM fun i ↦ do
      chain sk.P e i (← secret sk.P sk.S e i) 0 (x.getD i 0)
    let path ← path sk e
    pure (some (le 4 e ++ R ++ values.flatten ++ path.flatten))

def verify (pk m sig : Bytes) : Perm Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let root := pk.take N
    let P := pk.drop N
    let e := ofLe (sig.take 4)
    let x := digits (← digest P e m ((sig.drop 4).take N))
    if x.sum ≠ T then pure false else do
      let values := chunks ((sig.drop (4 + N)).take (V * N)) N
      let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
      let top ← climb P (← leaf P e ends) e (chunks (sig.drop (4 + N + V * N)) N)
      pure (top == root)

/-! ### The scheme in the model -/

/-- leanXMSS: a uniform 32-byte seed, leaf indices below `2^H`, messages of `MSG_LEN` bytes, and
signatures as bytes. -/
noncomputable def scheme :
    SignatureScheme (Vector UInt8 32) Bytes SecretKey (Fin (2 ^ H)) (Vector UInt8 MSG_LEN) Bytes where
  sampleSeed := $ᵗ Vector UInt8 32
  generateKeys seed := keygen seed.toList
  sign secretKey e message := sign secretKey e message.toList
  verify publicKey message signature := verify publicKey message.toList signature

end leanXmss.Spec
