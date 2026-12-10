import Tests.Vectors
import Proof.Generic.Definitions

/-!
# The hash calls of the scheme, on fixed inputs

Every hash of the proofs' scheme (`Proof/Generic/Definitions.lean`), over Keccak-f[1600], on
`P = 00 01 … 11`, the seed `S = 80 81 … 9f`, the randomizer's secret `SK.prf = 60 61 … 7f`, the leaf
index `e = 0x89abcdef` and the message `m = a0 a1 … c3`: the keys `P ‖ SK.prf` of `S`, a one-time
key's chain starts, a chain step, a leaf, a node, the randomizer `R0` and the message digest, with
their inputs. An addressed input is `P ‖ A ‖ payload`, the address `A` FIPS 205's compressed one,
`layer (1) ‖ tree (8) ‖ type (1) ‖ key pair (4) ‖ word 2 (4) ‖ word 3 (4)`, big-endian, written
`A(type, key pair, word 2, word 3)`. The expected values are computed outside Lean by
`evm/xmss.py`, its Keccak-256 pycryptodome's and its SHAKE256 Python's `hashlib`.
-/

namespace Tests.Derivations

open leanXMSS leanXMSS.HashSig leanXMSS.Generic

/-- Keccak-f[1600], in `Id`. -/
def keccakF : Model.KeccakState → Id Model.KeccakState := Keccak.keccakF1600

/-- The little-endian number of a list of bytes. -/
def ofBytes (n : ℕ) (bytes : List UInt8) : BitVec n :=
  BitVec.ofNat n (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The bytes of a hash value. -/
def bytes (d : Digest) : List UInt8 := littleEndianBytes 18 d

/-- `P`, bytes `00 01 … 11`. -/
def parameter : PublicParameter := ofBytes _ (ramp 18)

/-- `S`, bytes `80 81 … 9f`. -/
def seed : MasterSeed := ofBytes _ ((ramp 32).map (· + 0x80))

/-- `SK.prf`, bytes `60 61 … 7f`. -/
def prfKey : PrfKey := ofBytes _ ((ramp 32).map (· + 0x60))

/-- `m`, bytes `a0 a1 … c3`. -/
def message : Message := ofBytes _ ((ramp 36).map (· + 0xa0))

/-- `e`, the leaf index `0x89abcdef`: its key-pair field is `89 ab cd ef`. -/
def key : LeafIndex := ⟨0x89abcdef, by decide⟩

def chain : ChainIndex := ⟨3, by decide⟩

/-- A hash value, bytes `20 21 … 31`. -/
def left : Digest := ofBytes _ ((ramp 18).map (· + 0x20))

/-- A hash value, bytes `40 41 … 51`. -/
def right : Digest := ofBytes _ ((ramp 18).map (· + 0x40))

/-- A randomizer, bytes `40 41 … 51`: a randomizer is laid out big-endian. -/
def rightRandomizer : Randomizer := ofBigEndianBytes 18 ((ramp 18).map (· + 0x40))

/-- The hash value whose 18 bytes all equal `i`. -/
def constant (i : ℕ) : Digest := ofBytes _ (List.replicate 18 i.toUInt8)

/-! ## The keys: `SHAKE256("leanXMSS" ‖ 0^2 ‖ BE_32(0) ‖ BE_32(2^32 - 1) ‖ A(9, 0, 0, 0) ‖ S)`, 72
bytes, read to 50 -/

#guard keysInput seed = hex (
  "6c65616e584d5353000000000000ffffffff00000000000000000009000000000000000000000000" ++
  "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

/-- `P ‖ SK.prf` of `S`. -/
def keys : PublicParameter × PrfKey := Id.run (deriveKeys keccakF seed)

#guard bytes keys.1 = hex "0bb62b087b76e58b4cd6da255c4bca5c44a5"

#guard littleEndianBytes 32 keys.2 =
  hex "5cdfc8bf148ad139013209fdece30d131a32558d1e2fb9357d51f51d440170f4"

/-! ## The chain starts: `SHAKE256(P ‖ A(5, e, 0, 0) ‖ S)`, 72 bytes, read to 1296 -/

#guard secretsInput parameter key seed =
  ramp 18 ++ hex "0000000000000000000589abcdef0000000000000000" ++ (ramp 32).map (· + 0x80)

/-- The starts of the 72 chains of key `e`. -/
def secrets : ChainIndex → Digest :=
  Id.run (KeyGenerationAndSigning.otsSecrets keccakF parameter key seed)

-- Chains 0, 3 and 71.
#guard bytes (secrets ⟨0, by decide⟩) = hex "cc86198eefa9267a918e01956d855437f014"

#guard bytes (secrets chain) = hex "50966b51a46f35455fe915bfcbdb9caac353"

#guard bytes (secrets ⟨71, by decide⟩) = hex "2bc6b82bebbd7d23c778a2bea73df73ff784"

/-! ## A chain step: `P ‖ A(0, e, i, t) ‖ x`, 58 bytes

Step `t = 1` of chain `i = 3` from `x = 20 21 … 31`. -/

#guard thInput parameter (hashDomainFields (.chain key chain ⟨1, by decide⟩)) (littleEndianBytes 18 left) =
  ramp 18 ++ hex "0000000000000000000089abcdef0000000300000001" ++ (ramp 18).map (· + 0x20)

#guard bytes (Id.run (Verification.chainWalk keccakF parameter key chain 1 1 left)) =
  hex "8fb16d2b7c4e70a130f292f0879ae33ffdfe"

-- The three steps from position 0 to the chain's end.
#guard bytes (Id.run (Verification.chainWalk keccakF parameter key chain 0 3 left)) =
  hex "8c7c8ff14dac1e0deae426d3253129cd2aa9"

/-! ## A leaf: `P ‖ A(1, e, 0, 0) ‖ 00^18 ‖ 01^18 ‖ … ‖ 47^18`, 1336 bytes -/

#guard thInput parameter (hashDomainFields (.leaf key)) (digestsPayload fun c : ChainIndex ↦ constant c.val) =
  ramp 18 ++ hex "0000000000000000000189abcdef0000000000000000" ++
    (List.range 72).flatMap fun i ↦ List.replicate 18 i.toUInt8

#guard bytes (Id.run (Verification.leafHash keccakF parameter key fun c ↦ constant c.val)) =
  hex "04a8d118b5532004650ec7d6495582d106f2"

/-! ## A node: `P ‖ A(2, 0, z, j) ‖ left ‖ right`, 76 bytes

Node `j = 5` of level `z = 3`, from `left = 20 21 … 31` and `right = 40 41 … 51`. -/

#guard thInput parameter (hashDomainFields (.node 3 5)) (HashSig.OverPermutation.nodePayload left right) =
  ramp 18 ++ hex "00000000000000000002000000000000000300000005" ++
    (ramp 18).map (· + 0x20) ++ (ramp 18).map (· + 0x40)

#guard bytes (Id.run (Verification.tweakableHash keccakF parameter (.node 3 5)
    (HashSig.OverPermutation.nodePayload left right))) =
  hex "c108a1166b5f87c1b16a9b4ca2d20b60fbbc"

/-! ## The randomizer `R0`: the first 18 bytes of `H(SK.prf ‖ P ‖ M' ‖ BE_32(e))`, 118 bytes, read
big-endian; `M' = 00 1a ‖ "leanXMSS:n18:h32:w4v72T147" ‖ m` -/

#guard frame = hex "001a6c65616e584d53533a6e31383a6833323a773476373254313437"

#guard randomizerInput prfKey parameter message key =
  (ramp 32).map (· + 0x60) ++ ramp 18 ++ frame ++ (ramp 36).map (· + 0xa0) ++ hex "89abcdef"

/-- `R0`. -/
def randomizerBase : Randomizer :=
  Id.run (KeyGenerationAndSigning.randomizerBaseOf keccakF prfKey parameter message key)

#guard bigEndianBytes 18 randomizerBase = hex "00bcd2f89dc0e98492d38bf77bf36214e249"

/-! ## The message digest: the first 18 bytes of `H(R ‖ P ‖ root ‖ M' ‖ BE_32(e))`, 122 bytes

Under the root `left = 20 21 … 31`. -/

#guard digestInput rightRandomizer parameter left message key =
  (ramp 18).map (· + 0x40) ++ ramp 18 ++ (ramp 18).map (· + 0x20) ++ frame ++
    (ramp 36).map (· + 0xa0) ++ hex "89abcdef"

/-- The digest at `R = 40 41 … 51`. -/
def digest : Digest := Id.run (Verification.messageDigest keccakF parameter left key message rightRandomizer)

#guard bytes digest = hex "d1e41d094bf65e1eba054399364bbb9e9ad6"

-- The 72 digits, two bits each, most significant first. Their sum is 112, not the target 147: `R`
-- does not make the digest a codeword.
def digits (d : Digest) : List ℕ := List.ofFn fun i : ChainIndex ↦ (digestDigits d i).val

#guard digits digest =
  [3, 1, 0, 1, 3, 2, 1, 0, 0, 1, 3, 1, 0, 0, 2, 1, 1, 0, 2, 3, 3, 3, 1, 2, 1, 1, 3, 2, 0, 1, 3, 2,
   2, 3, 2, 2, 0, 0, 1, 1, 1, 0, 0, 3, 2, 1, 2, 1, 0, 3, 1, 2, 1, 0, 2, 3, 2, 3, 2, 3, 2, 1, 3, 2,
   2, 1, 2, 2, 3, 1, 1, 2]

#guard (digits digest).sum = 112 ∧ (Codeword.decode digest).isNone

-- The signer's randomizer: `R0 + c` for the least `c`, here `80160`, whose digest is a codeword.
def randomizer : Randomizer := randomizerBase + 80160

#guard bigEndianBytes 18 randomizer = hex "00bcd2f89dc0e98492d38bf77bf362161b69"

/-- The codeword. -/
def codeword : Digest :=
  Id.run (Verification.messageDigest keccakF parameter left key message randomizer)

#guard bytes codeword = hex "cfe8fde469d6fb7c6f32f79ff6fddfad1dab"

#guard (digits codeword).sum = 147 ∧ (Codeword.decode codeword).isSome

end Tests.Derivations
