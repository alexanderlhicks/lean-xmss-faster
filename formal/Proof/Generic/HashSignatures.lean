module

public import Proof.Transfer.SufCma
public import Scheme.Keccak

/-!
# Hash values, serialization and the generic combinators

The sizes and types of leanXMSS's proof form; its tweakable hash's input and truncation
(`hasherInput`, `truncateHash`); and, over a permutation `π` in any monad (namespace
`leanXmss.HashSig.OverPermutation`), the hash `H` (`keccakHash`), the hash chains and Merkle paths
(`walkChain`, `foldPath`) and Merkle trees (`buildTree`).

A hash value is 18 bytes; inside a hash input every 18-byte value is zero-padded to 32 bytes
(`padDigest`), as in `Scheme/Spec.lean` (`Spec.pad`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace leanXmss.HashSig

/-! ## The sizes and types -/

/-- `n`: a digest's bits (`144`, `18` bytes). -/
def digestBits : Nat := 144
/-- `w`: the bits of a Winternitz digit (`2`). -/
def winternitzBits : Nat := 2
def chainLength : Nat := 2 ^ winternitzBits
/-- The key's secret seed `S_0`, `256` bits. -/
abbrev MasterSeed := BitVec 256
/-- A digest: a tweakable hash's output, `n` bits (a chain value, a Merkle node, a root). -/
abbrev Digest := BitVec digestBits
/-- The hash `H`'s output, `256` bits, before truncation to a digest. -/
abbrev HashOutput := BitVec 256
/-- A message, `288` bits (`36` bytes). -/
abbrev Message := BitVec 288
/-- The public parameter `P`, `144` bits, prefixed (padded) to every addressed hash call. -/
abbrev PublicParameter := BitVec digestBits
abbrev Randomizer := Digest
/-- A Winternitz digit: a position on a hash chain. -/
abbrev WinternitzDigit := Fin chainLength
/-- A step along a chain, from position `t` to `t + 1`: `0` to `chainLength - 2`. -/
abbrev ChainStep := Fin (chainLength - 1)
abbrev HashInput := List UInt8

/-- `Truncate_18`: keep the first 18 bytes of a hash output, the low 144 bits of the
little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- leanXMSS's public key `pk = (root, P)`. -/
structure PublicKey where
  /-- The Merkle root over the key's one-time public keys. -/
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

def littleEndianBytes (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- An 18-byte value in a hash input: its bytes, little-endian, then 14 zero bytes (32 bytes). -/
def padDigest (value : Digest) : HashInput :=
  littleEndianBytes 18 value ++ List.replicate 14 0

/-- `root || P`, 36 bytes. -/
def PublicKey.toBytes (publicKey : PublicKey) : List UInt8 :=
  littleEndianBytes 18 publicKey.root ++ littleEndianBytes 18 publicKey.parameter

/-- `pad(d_0) || ... || pad(d_{n-1})`, 32 bytes each: a one-time key's chain ends, which its leaf
hashes. -/
def digestsPayload {n : Nat} (digests : Fin n → Digest) : HashInput :=
  (List.ofFn digests).flatMap padDigest

/-- The first `n` base-`2^w` digits of a digest, little endian: digit `i` is bits `w i` to
`w i + w - 1`, how far a WOTS+C signature opens chain `i`. -/
def digestDigits {n : Nat} (digest : Digest) (i : Fin n) : WinternitzDigit :=
  (digest.extractLsb' (winternitzBits * i.val) winternitzBits).toFin

def digitSum {n : Nat} (word : Fin n → WinternitzDigit) : Nat := ∑ i, (word i).val

/- A test of a digit sum is decided by the sum, which the elaborator must not evaluate when it
compiles a match on a decoded digest (72 digits exceed its recursion depth). -/
attribute [irreducible] digitSum

/-- `pad(prefix) || address || payload`: the input of the tweakable hash
`Truncate_18(H(pad(P) || A || payload))`, `P` the public parameter. -/
def hasherInput (hashPrefix : PublicParameter) (address payload : HashInput) : HashInput :=
  padDigest hashPrefix ++ address ++ payload

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace OverPermutation

open leanXmss.Model (KeccakState)
open leanXmss.Keccak (digestBytes keccak256With)

/-! ## Chains, Merkle paths and trees, and the hash, over a permutation `π` -/

/-- Run the `n` computations in index order and collect their results. Index `i` reads the first
result or the rest's at `i - 1` directly, as `Fin.cases` would, whose compiled form evaluates
every index below `i`. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return fun i => if h : i.val = 0 then head else tail ⟨i.val - 1, by omega⟩

/-- `steps` steps of a hash chain from position `start`: the step leaving position
`t < stepFunctionCount` is `step t`, and a walk past position `stepFunctionCount` gives `0`. -/
def walkChain {m : Type → Type} [Monad m] {stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → Digest → m Digest) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← walkChain step start steps value
      if h : start + steps < stepFunctionCount then step ⟨start + steps, h⟩ previous else pure 0

/-- `pad(left) || pad(right)`, 64 bytes. -/
def nodePayload (left right : Digest) : HashInput :=
  padDigest left ++ padDigest right

/-- Fold the leaf at index `leafIndex` and its path, the sibling at level `l` being
`siblingAtLevel l`, up `levels` levels: the node at level `l + 1` is
`node l (leafIndex / 2^(l + 1))` of its children in index order. -/
def foldPath {m : Type → Type} [Monad m] (node : Nat → Nat → HashInput → m Digest)
    (leafIndex : Nat) (siblingAtLevel : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | l + 1, value => do
      let current ← foldPath node leafIndex siblingAtLevel l value
      node l (leafIndex / 2 ^ (l + 1))
        (if leafIndex.testBit l then nodePayload (siblingAtLevel l) current
          else nodePayload current (siblingAtLevel l))

/-- Node `index` at level `level` of the Merkle tree over the leaves `leaf i`: the node at level
`l + 1` is `node l index` of its two children. -/
def buildTree {m : Type → Type} [Monad m] (leaf : Nat → m Digest)
    (node : Nat → Nat → HashInput → m Digest) : Nat → Nat → m Digest
  | 0, index => leaf index
  | l + 1, index => do
      let left ← buildTree leaf node l (2 * index)
      let right ← buildTree leaf node l (2 * index + 1)
      node l index (nodePayload left right)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The hash `H`**: Keccak-256 over the permutation `π` (`keccak256With`), its digest's 32 bytes
(`digestBytes`) read as a little-endian number. -/
def keccakHash (input : HashInput) : m HashOutput :=
  (fun digest ↦ BitVec.ofNat 256 ((digestBytes digest).foldr (fun b acc ↦ b.toNat + 256 * acc) 0))
    <$> keccak256With π input

end OverPermutation

end leanXmss.HashSig

end
