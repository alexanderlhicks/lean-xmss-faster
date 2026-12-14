module

public import Scheme.Shake
public import Scheme.Core.Reference
public import Model.SignatureScheme

@[expose] public section

/-!
# leanXMSS

The scheme, over the model's permutation `π` (Keccak-f[1600]): every hash is Keccak-256 or SHAKE256,
the sponges of `Scheme/Keccak.lean` and `Scheme/Shake.lean` over `π`. Keys, messages and signatures
are byte strings.

One Merkle tree of height 32 over `2^32` WOTS+C one-time keys: the signer signs with the key at the
leaf index its caller gives, and the caller must never give one leaf index twice.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model

/-- A computation that calls the permutation. -/
abbrev Perm := OracleComp RandomPermutationOracles

/-! ### Hashes -/

/-- Keccak-256 over `π`. -/
def keccak256 (data : Bytes) : Perm Bytes :=
  Keccak.digestBytes <$> Keccak.keccak256With queryPermutation data

/-- SHAKE256 over `π`, read to `length` bytes. -/
def shake256 (data : Bytes) (length : ℕ) : Perm Bytes :=
  Vector.toList <$> Keccak.shake256With queryPermutation data length

abbrev th := Gen.th keccak256

/-- SHAKE256 over `π` with the read length selected by the reference. -/
def oracleShake (data : Bytes) (read : HashSig.XofRead) : Perm Bytes := shake256 data read.bytes

/-- `count` secrets from one SHAKE256 call, `N` bytes each, in order. -/
def secrets (P S : Bytes) (count : ℕ) (address : Bytes) : Perm (List Bytes) :=
  (chunks · N) <$> shake256 (P ++ address ++ S) (count * N)

/-- The levels of a tree of height `height` above `leaves`, the leaves from index `first` on, a
multiple of `2^height`: level `z` holds the nodes from `first / 2^z` on; `node z j x` hashes the two
children `x` of node `j` at height `z`. -/
abbrev merkle := Gen.merkle (M := Perm)

/-- The root from the leaf at index `e` and its siblings. -/
abbrev climb := Gen.climb (M := Perm)

/-! ### WOTS+C: the one-time key at leaf index `e` -/

abbrev chain := Gen.chain keccak256

/-- The `V` digits of the digest of `m` at leaf index `e` under the randomizer `R`, two bits each,
most significant first in each byte. -/
abbrev digits := Gen.digits keccak256

abbrev wotsSecrets := Gen.wotsSecrets oracleShake

abbrev wotsPk := Gen.wotsPk keccak256 oracleShake

abbrev wotsPkFromSig := Gen.wotsPkFromSig keccak256

abbrev treeNode := Gen.treeNode keccak256

/-! ### Key generation, signing, verification -/

/-- The key of the seed `S`: `P` and the randomizer's secret from one SHAKE256 call, whose input
binds the key's first and last leaf index, `0` and `2^H - 1`; the public key is `root ‖ P`. Every
one of the `2^H` one-time keys is hashed. -/
def keygen := Gen.keygen keccak256 oracleShake

/-- The least randomizer `R0 + c`, big-endian modulo `2^(8 N)`, `c` from `c` on, whose digits sum to
`T`, with the digits, in `attempts` tries. -/
abbrev randomizer := Gen.randomizer keccak256

/-- The path of leaf `e`: the levels below `CACHED` rebuilt from the `2^CACHED` one-time keys under
the node of level `CACHED` above `e`, the levels from `CACHED` up read from the key. -/
abbrev path := Gen.path keccak256 oracleShake

/-- The signature of `m` at leaf index `e`: the least randomizer from `R0` on whose digits sum to
`T`, the chains opened at its digits, the path. -/
abbrev sign := Gen.sign keccak256 oracleShake

abbrev verify := Gen.verify keccak256

/-! ### The scheme in the model -/

/-- leanXMSS: a uniform 32-byte seed, leaf indices below `2^H`, messages of `MSG_LEN` bytes, and
signatures as bytes. -/
noncomputable def scheme :
    SignatureScheme (Vector UInt8 32) Bytes SecretKey (Fin (2 ^ H)) (Vector UInt8 MSG_LEN) Bytes where
  sampleSeed := $ᵗ Vector UInt8 32
  generateKeys seed := keygen seed.toList
  sign secretKey e message := sign secretKey e message.toList
  verify publicKey e message signature := verify publicKey e message.toList signature

end leanXMSS.Spec
