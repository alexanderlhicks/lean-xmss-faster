module

public import Proof.Generic.HashSignatures

/-!
# leanXMSS, the proofs' form

The leanXMSS scheme (key generation, signing, verification, hashing with Keccak-256 over a
permutation `π`) with structured keys and signatures (namespace `leanXmss.Generic`), on the types and
combinators of `Proof/Generic/HashSignatures.lean`, and the internal SUF-CMA game of
`Proof/Transfer/SufCma.lean` instantiated with it (`RandomPermutationModel.sufCmaScheme`). Over a
fixed permutation it computes what `Scheme/Spec.lean` computes, byte for byte: the same hash inputs
(`Spec.th`'s `pad P ‖ A ‖ x`); only the order of the calls differs (the tree is built depth first,
a key's chain starts are derived before its chains are walked).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

/-!
## leanXMSS

The scheme of `Scheme/Spec.lean`: one Merkle tree of height 32 over the `2^32` WOTS+C
one-time keys. A leaf index `idx < 2^32` signs with key `idx`.

* WOTS+C: 72 chains of 4 positions. An 18-byte digest is read as 72 base-4 digits, little endian,
  one per chain; it is a codeword when they sum to 147.
* Every hash input is `pad(P) || A || payload`: the 18-byte public parameter zero-padded to 32
  bytes, leanXMSS's 16-byte address `lo (4 bytes) || hi (3 bytes) || (type + 32 step) || 0^64`, then
  the payload, in which every 18-byte value is zero-padded to 32 bytes. A chain step's address
  carries the step but not the chain, whose index follows the value in the payload.
* `H` is the leanVM hash, Keccak-256 on the bytes of its input, over a permutation `π` of the Keccak
  state (`keccakHash`): in the end statement (the last section) the random permutation.
* The secret key is the 32-byte seed `S_0` and the public parameter `P` (`SecretKey`). Every
  secret derives from `S = H("leanXMSS" || S_0)`, all 32 bytes: chain `i` of key `e` starts at
  `Th(P, A_prf(i, e), S)`, and `P` is `Th(0, A_param, S || LE_32(0) || LE_32(2^32 - 1))`; key
  generation keeps `P` in the key, and the signer derives `S` again at each signature.
* Signing a message `M` with key `e`: `R0 = Th(P, A_rnd(e), S || M)`, then the least `c < 2^32`
  such that `Th(P, A_msg(e), M || pad(R0 + c))` is a codeword, `R0 + c` modulo `2^144`.
-/

namespace leanXmss.Generic

open leanXmss.HashSig

/-! ### leanXMSS's parameters, types and hash-input layout -/

/-- `v`, the chains of a one-time key. -/
def chainCount : Nat := 72
/-- `T`, the sum of a codeword's `v` digits. -/
def targetSum : Nat := 147
/-- `h`, the height of the tree. -/
def logLifetime : Nat := 32
def lifetime : Nat := 2 ^ logLifetime
/-- Randomizer trials per one-time signature, `A_max`. -/
def randomizerAttemptLimit : Nat := 2 ^ 32

/-- `idx`, a leaf index: the one-time key that signs at it, and that key's leaf of the tree. -/
abbrev LeafIndex := Fin lifetime
/-- `i`, a chain of a one-time key. -/
abbrev ChainIndex := Fin chainCount
/-- The `v` digits a codeword assigns to the chains: how far each chain is opened. -/
abbrev Encoding := ChainIndex → WinternitzDigit

/-- The secret key: the key's seed `S_0`, from which every secret derives, and the public
parameter `P`, which key generation derived from it. The deployed key also holds levels 10 to 32
of the tree, hashes that this signer computes again. -/
structure SecretKey where
  keySeed : MasterSeed
  parameter : PublicParameter

/-- The leaf index, the randomizer, the chain values, then the path: 1894 bytes. -/
structure Signature where
  leafIndex : LeafIndex
  /-- The randomizer `R0 + c` that makes the message digest a codeword. -/
  randomizer : Randomizer
  /-- Chain `i` opened to its codeword digit. -/
  chainValues : ChainIndex → Digest
  /-- The siblings from the leaf up to the root, one per level. -/
  authenticationPath : Fin logLifetime → Digest
deriving DecidableEq

/-- A hash call's address `A`, field by field; `addressBytes` lays it out in 16 bytes. -/
structure TweakFields where
  /-- The hash call's type. -/
  tag : BitVec 5
  /-- The chain step, for a chain's hash. -/
  step : BitVec 3
  /-- The high field, `24` bits, which each hash type fills (`hashDomainFields`). -/
  hi : BitVec 24
  /-- The low field, `32` bits, likewise (a key or node index). -/
  lo : BitVec 32
deriving DecidableEq

/-- The 16 address bytes `lo || hi || (tag + 32 * step) || 0^64`, each field little-endian. -/
def addressBytes (fields : TweakFields) : HashInput :=
  littleEndianBytes 4 fields.lo ++ littleEndianBytes 3 fields.hi ++
    littleEndianBytes 1 (fields.step ++ fields.tag) ++ littleEndianBytes 8 0

def tweakFields (tag step hi lo : Nat) : TweakFields :=
  ⟨BitVec.ofNat 5 tag, BitVec.ofNat 3 step, BitVec.ofNat 24 hi, BitVec.ofNat 32 lo⟩

def thInput (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) :
    HashInput :=
  hasherInput parameter (addressBytes fields) payload

/-- The verification hash domains. A node at `level` is node `nodeIndex` of tree level `level`,
above the leaf indices `idx` with `idx / 2^level = nodeIndex`. -/
inductive HashDomain where
  | chain (key : LeafIndex) (step : ChainStep)
  /-- Key `key`'s leaf, the hash of its chain ends. -/
  | leaf (key : LeafIndex)
  | node (level : Nat) (nodeIndex : Nat)
  | message (key : LeafIndex)
deriving DecidableEq

def hashDomainFields : HashDomain → TweakFields
  | .chain key step => tweakFields 1 step 0 key
  | .leaf key => tweakFields 2 0 0 key
  | .node level nodeIndex => tweakFields 3 0 level nodeIndex
  | .message key => tweakFields 12 0 0 key

/-- `leanXMSS`, the 8 ASCII bytes hashed before the key's seed. -/
def seedTag : HashInput := [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53]

/-- The seed derivations: the parameter (under `P = 0`), and the start of chain `i` of a one-time
key (`A_prf(i, e)`, type `0`). -/
inductive KeygenDomain where
  | parameter
  | oneTimeChain (key : LeafIndex) (chainIndex : ChainIndex)
deriving DecidableEq

def keygenDomainFields : KeygenDomain → TweakFields
  | .parameter => tweakFields 5 0 0 0
  | .oneTimeChain key chainIndex => tweakFields 0 0 chainIndex key

section TweakableHash

open leanXmss.Model (KeccakState)
open leanXmss.HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Th(P, A, M) = Truncate_18(H(pad(P) || A || M))`. -/
def th (parameter : PublicParameter) (fields : TweakFields) (payload : HashInput) : m Digest := do
  return truncateHash (← keccakHash π (thInput parameter fields payload))

/-- `S = H("leanXMSS" || S_0)`, all 32 bytes: the seed the scheme derives every secret from. -/
def schemeSeedOf (masterSeed : MasterSeed) : m MasterSeed :=
  keccakHash π (seedTag ++ littleEndianBytes 32 masterSeed)

end TweakableHash

/-! #### The codeword -/

namespace Codeword

/-- A codeword: its `v = 72` digits (`digestDigits`), which are all of its bits, sum to `T`. -/
abbrev Valid (digest : Digest) : Prop :=
  digitSum (digestDigits digest : Encoding) = targetSum

def decode (digest : Digest) : Option Encoding :=
  if Valid digest then some (digestDigits digest) else none

end Codeword

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

namespace Verification

open leanXmss.Model (KeccakState)
open leanXmss.HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

abbrev tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest :=
  th π parameter (hashDomainFields domain) payload

/-! #### The one-time signature -/

/-- `pad(value) || LE_128(i)`, 48 bytes. -/
def chainPayload (chainIndex : ChainIndex) (value : Digest) : HashInput :=
  padDigest value ++ littleEndianBytes 16 (BitVec.ofNat 128 chainIndex.val)

/-- Chain `i` of a one-time key; the step leaving position `s` carries step `s`. -/
def chainWalk (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHash π parameter (.chain key step) (chainPayload chainIndex value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalk π parameter key chainIndex digit.val (chainLength - 1 - digit.val) value

def leafHash (parameter : PublicParameter) (key : LeafIndex) (endpoints : ChainIndex → Digest) :
    m Digest :=
  tweakableHash π parameter (.leaf key) (digestsPayload endpoints)

/-- `D = Th(P, A_msg(e), M || pad(rho))`. -/
def messageDigest (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) : m Digest :=
  tweakableHash π parameter (.message key)
    (littleEndianBytes 32 message ++ padDigest randomizer)

/-- `Ots.leaf`: the leaf a claimed one-time signature recovers, or nothing if its
digest is not a codeword. -/
def otsLeaf (parameter : PublicParameter) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) (values : ChainIndex → Digest) : m (Option Digest) := do
  let digest ← messageDigest π parameter key message randomizer
  let some encoding := Codeword.decode digest | return none
  let endpoints ← sequenceFin fun chainIndex =>
    recoverChain π parameter key chainIndex (encoding chainIndex) (values chainIndex)
  let value ← leafHash π parameter key endpoints
  return some value

/-! #### The tree -/

/-- `Tree.fold`: fold a key's leaf and path up `levels` levels, into the root at `h`. -/
def treeFold (parameter : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest) :
    Nat → Digest → m Digest :=
  foldPath (fun level nodeIndex ↦ tweakableHash π parameter (.node (level + 1) nodeIndex))
    key.val fun level ↦ if h : level < logLifetime then path ⟨level, h⟩ else 0

/-! #### Verification -/

/-- `Ver(pk, m, sigma)`: recover the leaf of the signature's key from the message, fold it and the
path into a root, and compare it with the public key. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool := do
  let leafIndex := signature.leafIndex
  let some leaf ← otsLeaf π publicKey.parameter leafIndex message signature.randomizer
      signature.chainValues | return false
  let root ← treeFold π publicKey.parameter leafIndex signature.authenticationPath logLifetime leaf
  return decide (root = publicKey.root)

end Verification

/-- **leanXMSS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. The leaf index
is the signature's. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (Verification.verify (m := Id) leanXmss.Keccak.keccakF1600 publicKey message signature)

namespace KeyGenerationAndSigning

open Verification leanXmss.HashSig.OverPermutation
open leanXmss.Model (KeccakState)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The starts of the `v` chains of a one-time key: chain `i` of key `e` starts at
`Th(P, A_prf(i, e), S)`. -/
def otsSecrets (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chainIndex : ChainIndex =>
    th π parameter (keygenDomainFields (.oneTimeChain key chainIndex)) (littleEndianBytes 32 seed)

def oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    m (ChainIndex → Digest) := do
  let secrets ← otsSecrets π parameter key seed
  sequenceFin fun chainIndex =>
    chainWalk π parameter key chainIndex 0 (chainLength - 1) (secrets chainIndex)

def otsSignFrom (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed)
    (message : Message) (randomizerBase : Randomizer) :
    Nat → Nat → m (Option (Randomizer × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomizer := randomizerBase + BitVec.ofNat digestBits trial
      let digest ← messageDigest π parameter key message randomizer
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecrets π parameter key seed
          let values ← sequenceFin fun chainIndex =>
            chainWalk π parameter key chainIndex 0 (encoding chainIndex).val (secrets chainIndex)
          return some (randomizer, values)
      | none => otsSignFrom parameter key seed message randomizerBase attempts (trial + 1)

/-- `Ots.sign`: derive `R0`, take the least admissible trial, then open the chains. -/
def otsSign (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed)
    (message : Message) : m (Option (Randomizer × (ChainIndex → Digest))) := do
  -- `R0`, the randomizer base (type `7`)
  let randomizerBase ← th π parameter (tweakFields 7 0 0 key)
    (littleEndianBytes 32 seed ++ littleEndianBytes 32 message)
  otsSignFrom π parameter key seed message randomizerBase randomizerAttemptLimit 0

/-- Node `nodeIndex` at level `level` of the tree, from the one-time keys below it: node `j` of
level `level` is above the leaf indices `idx` with `idx / 2^level = j`. -/
def treeNode (parameter : PublicParameter) (seed : MasterSeed) : Nat → Nat → m Digest :=
  buildTree (fun nodeIndex ↦ do
      let key : LeafIndex := ⟨nodeIndex % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash π parameter key (← oneTimePublicKey π parameter key seed))
    fun level nodeIndex ↦ tweakableHash π parameter (.node (level + 1) nodeIndex)

/-- The path of key `e`: at each level, the sibling of the node above `e`. -/
def treePath (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    treeNode π parameter seed level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- The public parameter of the scheme seed `S`:
`Th(0^144, A_param, S || LE_32(0) || LE_32(2^32 - 1))`, the seed, then the first and the last leaf
index of the key, which has them all. -/
def publicParameterOf (seed : MasterSeed) : m PublicParameter :=
  th π 0 (keygenDomainFields .parameter)
    (littleEndianBytes 32 seed ++ littleEndianBytes 4 (BitVec.ofNat 32 0) ++
      littleEndianBytes 4 (BitVec.ofNat 32 (lifetime - 1)))

/-- `Gen`: hash the seed `S_0` into `S`, derive the public parameter and build the tree; the
secret key is `S_0` and the public parameter. -/
def keygenFromSeed (masterSeed : MasterSeed) : m (PublicKey × SecretKey) := do
  let seed ← schemeSeedOf π masterSeed
  let parameter ← publicParameterOf π seed
  let root ← treeNode π parameter seed logLifetime 0
  return (⟨root, parameter⟩, ⟨masterSeed, parameter⟩)

/-- `Sign` at leaf index `idx` with the scheme seed `S` and the public parameter: key `idx` signs
`m`, and the signature carries the key's path. -/
def signWithSchemeSeed (seed : MasterSeed) (parameter : PublicParameter) (leafIndex : LeafIndex)
    (message : Message) : m (Option Signature) := do
  let some (randomizer, values) ← otsSign π parameter leafIndex seed message | return none
  let path ← treePath π parameter seed leafIndex
  return some ⟨leafIndex, randomizer, values, path⟩

/-- `Sign` at leaf index `idx`: the scheme seed `S = H(leanXMSS || S_0)` of the key's seed, then
the signature with `S` and the key's public parameter. -/
def sign (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    m (Option Signature) := do
  let seed ← schemeSeedOf π secretKey.keySeed
  signWithSchemeSeed π seed secretKey.parameter leafIndex message

end KeyGenerationAndSigning

/-! ## Signing requests, forgeries and transcripts -/

structure SigningRequest where
  leafIndex : LeafIndex
  message : Message
deriving DecidableEq

/-- A claimed forgery: a message and a signature, which carries its leaf index. -/
structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

abbrev SigningOracleSpec := SigningRequest →ₒ Option Signature

namespace SigningTranscript

abbrev NoLeafIndexReused (log : QueryLog SigningOracleSpec) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

end SigningTranscript

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open leanXmss.Model leanXmss.Transfer leanXmss.Transfer.SufCma

/-- leanXMSS in the generic SUF-CMA game, over `π` (`queryPermutation`): the seed, key generation,
the signer of a request, the verifier, and the winning condition: a valid transcript without the
forgery (`SignerReturnedForgery`). -/
noncomputable def sufCmaScheme :
    Scheme MasterSeed PublicKey SecretKey SigningRequest (Option Signature) Forgery where
  sampleSeed := sampleMasterSeed
  generateKeys := KeyGenerationAndSigning.keygenFromSeed queryPermutation
  sign sk request := KeyGenerationAndSigning.sign queryPermutation sk request.leafIndex
      request.message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (SigningTranscript.NoLeafIndexReused log ∧
      ¬SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature)

end RandomPermutationModel

end leanXmss.Generic

end
