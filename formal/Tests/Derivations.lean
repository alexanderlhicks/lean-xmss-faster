import Tests.Vectors
import Proof.Generic.Definitions

/-!
# The hash calls of the scheme, on fixed inputs

Every hash of the proofs' scheme (`Proof/Generic/Definitions.lean`), over Keccak-f[1600], on
`P = 00 01 … 11`, the key's seed `S_0 = 80 81 … 9f`, the leaf index `e = 0x89abcdef` and the
message `m = a0 a1 … c3`: the seed `S`, the public parameter, a chain's start, a chain step, a leaf,
a node, the randomizer `R0` and the message digest, with their inputs `pad(P) ‖ A ‖ payload`.
The address `A` is `lo (4) ‖ hi (3) ‖ type + 32 step (1) ‖ 0^8`, little-endian, written
`A(type, hi, lo, step)`; an 18-byte value in an input is zero-padded to 32 bytes. The expected values
are computed outside Lean by `evm/xmss.py`, its Keccak-256 pycryptodome's.
-/

namespace Tests.Derivations

open leanXmss leanXmss.HashSig leanXmss.Generic

/-- Keccak-f[1600], in `Id`. -/
def keccakF : Model.KeccakState → Id Model.KeccakState := Keccak.keccakF1600

/-- The little-endian number of a list of bytes. -/
def ofBytes (n : ℕ) (bytes : List UInt8) : BitVec n :=
  BitVec.ofNat n (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The bytes of a hash value. -/
def bytes (d : Digest) : List UInt8 := littleEndianBytes 18 d

/-- `P`, bytes `00 01 … 11`. -/
def parameter : PublicParameter := ofBytes _ (ramp 18)

/-- `S_0`, bytes `80 81 … 9f`. -/
def keySeed : MasterSeed := ofBytes _ ((ramp 32).map (· + 0x80))

/-- `m`, bytes `a0 a1 … c3`. -/
def message : Message := ofBytes _ ((ramp 36).map (· + 0xa0))

/-- `e`, the leaf index `0x89abcdef`: its address field is `ef cd ab 89`. -/
def key : LeafIndex := ⟨0x89abcdef, by decide⟩

def chain : ChainIndex := ⟨3, by decide⟩

/-- A hash value, bytes `20 21 … 31`. -/
def left : Digest := ofBytes _ ((ramp 18).map (· + 0x20))

/-- A hash value, bytes `40 41 … 51`. -/
def right : Digest := ofBytes _ ((ramp 18).map (· + 0x40))

/-- The hash value whose 18 bytes all equal `i`. -/
def constant (i : ℕ) : Digest := ofBytes _ (List.replicate 18 i.toUInt8)

/-- `pad(P)`, 32 bytes. -/
def paddedParameter : List UInt8 := ramp 18 ++ List.replicate 14 0

/-! ## The seed: `S = H("leanXMSS" ‖ S_0)`, all 32 bytes -/

#guard seedTag ++ littleEndianBytes 32 keySeed = hex (
  "6c65616e584d5353808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

/-- `S`. -/
def seed : MasterSeed := Id.run (schemeSeedOf keccakF keySeed)

#guard littleEndianBytes 32 seed =
  hex "5cc57dbbe621865e564524b7e447e2b88ba452bc6014a9047c2751f57014dde7"

/-! ## The public parameter: `pad(0) ‖ A(5, 0, 0) ‖ S ‖ LE_32(0) ‖ LE_32(2^32 - 1)`, 88 bytes -/

#guard thInput 0 (keygenDomainFields .parameter)
    (littleEndianBytes 32 seed ++ littleEndianBytes 4 (BitVec.ofNat 32 0) ++
      littleEndianBytes 4 (BitVec.ofNat 32 (lifetime - 1))) =
  List.replicate 32 0 ++ hex "00000000000000050000000000000000" ++ littleEndianBytes 32 seed ++
    hex "00000000ffffffff"

#guard bytes (Id.run (KeyGenerationAndSigning.publicParameterOf keccakF seed)) =
  hex "6586e904ecf183073dfceee1063e675351b2"

/-! ## A chain's start: `pad(P) ‖ A(0, i, e) ‖ S`, 80 bytes -/

#guard thInput parameter (keygenDomainFields (.oneTimeChain key chain)) (littleEndianBytes 32 seed) =
  paddedParameter ++ hex "efcdab89030000000000000000000000" ++ littleEndianBytes 32 seed

/-- The starts of the 72 chains of key `e`. -/
def secrets : ChainIndex → Digest :=
  Id.run (KeyGenerationAndSigning.otsSecrets keccakF parameter key seed)

-- Chains 0, 3 and 71.
#guard bytes (secrets ⟨0, by decide⟩) = hex "f3beb5852889952d809d2c828765bedcb432"

#guard bytes (secrets chain) = hex "305a247c5aea6f66a97ddaa10677034fc5ce"

#guard bytes (secrets ⟨71, by decide⟩) = hex "fa867a6d8973abbef2d6d0ce5f3622f1faa6"

/-! ## A chain step: `pad(P) ‖ A(1, 0, e, t) ‖ pad(x) ‖ LE_128(i)`, 128 bytes

Step `t = 1` of chain `i = 3` from `x = 20 21 … 31`: the address carries the step, the chain index
follows the value. -/

#guard thInput parameter (hashDomainFields (.chain key ⟨1, by decide⟩))
    (Verification.chainPayload chain left) =
  paddedParameter ++ hex "efcdab89000000210000000000000000" ++
    (ramp 18).map (· + 0x20) ++ List.replicate 14 0 ++ hex "03000000000000000000000000000000"

#guard bytes (Id.run (Verification.chainWalk keccakF parameter key chain 1 1 left)) =
  hex "1069a4cd66ccef21535040ffcc8f0cc19615"

-- The three steps from position 0 to the chain's end.
#guard bytes (Id.run (Verification.chainWalk keccakF parameter key chain 0 3 left)) =
  hex "b6a5ff37a26ef95348f8b475fe68e63fcee8"

/-! ## A leaf: `pad(P) ‖ A(2, 0, e) ‖ pad(00^18) ‖ pad(01^18) ‖ … ‖ pad(47^18)`, 2352 bytes -/

#guard thInput parameter (hashDomainFields (.leaf key)) (digestsPayload fun c : ChainIndex ↦ constant c.val) =
  paddedParameter ++ hex "efcdab89000000020000000000000000" ++
    (List.range 72).flatMap fun i ↦ List.replicate 18 i.toUInt8 ++ List.replicate 14 0

#guard bytes (Id.run (Verification.leafHash keccakF parameter key
    fun c ↦ constant c.val)) =
  hex "3060763a6c4f7cf03814c8b9ed20b80409ab"

/-! ## A node: `pad(P) ‖ A(3, z, j) ‖ pad(left) ‖ pad(right)`, 112 bytes

Node `j = 5` of level `z = 3`, from `left = 20 21 … 31` and `right = 40 41 … 51`. -/

#guard thInput parameter (hashDomainFields (.node 3 5)) (OverPermutation.nodePayload left right) =
  paddedParameter ++ hex "05000000030000030000000000000000" ++
    (ramp 18).map (· + 0x20) ++ List.replicate 14 0 ++ (ramp 18).map (· + 0x40) ++
      List.replicate 14 0

#guard bytes (Id.run (Verification.tweakableHash keccakF parameter (.node 3 5)
    (OverPermutation.nodePayload left right))) =
  hex "f287d9993fedbfdb965ab120ca738174745e"

/-! ## The randomizer `R0`: `pad(P) ‖ A(7, 0, e) ‖ S ‖ m`, 116 bytes -/

#guard thInput parameter (tweakFields 7 0 0 key)
    (littleEndianBytes 32 seed ++ littleEndianBytes 36 message) =
  paddedParameter ++ hex "efcdab89000000070000000000000000" ++ littleEndianBytes 32 seed ++
    (ramp 36).map (· + 0xa0)

#guard bytes (Id.run (th keccakF parameter (tweakFields 7 0 0 key)
    (littleEndianBytes 32 seed ++ littleEndianBytes 36 message))) =
  hex "8bc93a4c1c2662fdac7def446b83373a2c93"

/-! ## The message digest: `pad(P) ‖ A(12, 0, e) ‖ m ‖ pad(R)`, 116 bytes -/

#guard thInput parameter (hashDomainFields (.message key))
    (littleEndianBytes 36 message ++ padDigest right) =
  paddedParameter ++ hex "efcdab890000000c0000000000000000" ++ (ramp 36).map (· + 0xa0) ++
    (ramp 18).map (· + 0x40) ++ List.replicate 14 0

/-- The digest at `R = 40 41 … 51`. -/
def digest : Digest := Id.run (Verification.messageDigest keccakF parameter key message right)

#guard bytes digest = hex "d40e0f6826f36977492d017d03ed76a52b3e"

-- The 72 digits, two bits each, little-endian. Their sum is 108, not the target 147: `R` does not
-- make the digest a codeword.
def digits (d : Digest) : List ℕ := List.ofFn fun i : ChainIndex ↦ (digestDigits d i).val

#guard digits digest =
  [0, 1, 1, 3, 2, 3, 0, 0, 3, 3, 0, 0, 0, 2, 2, 1, 2, 1, 2, 0, 3, 0, 3, 3, 1, 2, 2, 1, 3, 1, 3, 1,
   1, 2, 0, 1, 1, 3, 2, 0, 1, 0, 0, 0, 1, 3, 3, 1, 3, 0, 0, 0, 1, 3, 2, 3, 2, 1, 3, 1, 1, 1, 2, 2,
   3, 2, 2, 0, 2, 3, 3, 0]

#guard (digits digest).sum = 108 ∧ (Codeword.decode digest).isNone

-- The signer's randomizer: `R0 + c` for the least `c`, here `96338`, whose digest is a codeword.
def randomizer : Randomizer := ofBytes _ (hex "8bc93a4c1c2662fdac7def446b83373a2c93") + 96338

#guard bytes randomizer = hex "dd413c4c1c2662fdac7def446b83373a2c93"

/-- The codeword. -/
def codeword : Digest :=
  Id.run (Verification.messageDigest keccakF parameter key message randomizer)

#guard bytes codeword = hex "f9bfb973f624a6683cfd79ae8f3dfdfbbeaf"

#guard (digits codeword).sum = 147 ∧ (Codeword.decode codeword).isSome

end Tests.Derivations
