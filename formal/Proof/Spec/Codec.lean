module

public import Proof.Spec.Bytes
public import Proof.Spec.LiftSpec
public import Proof.Spec.LiftRpm

@[expose] public section

/-!
# The byte encoding

The codec between the proofs' values (`Proof/Generic/Definitions.lean`) and the spec's bytes
(`Scheme/Spec.lean`): seeds, messages, leaf indices, hash values, public keys and signatures; and the
spec's hash input pieces (`pad`, `adrs`) as the proofs' (`padDigest`, `addressBytes`), so that a hash
of the spec under a fixed permutation is the encoding of the proofs' hash (`runFixed_th_enc`).
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

/-! ## Encoders and decoders -/

/-- A hash value as its 18 bytes. -/
def encDigest (d : Digest) : Bytes := le N d.toNat

/-- 18 bytes as a hash value. -/
def decDigest (l : Bytes) : Digest := ofBytes 18 l

/-- A public key as `root ‖ P`. -/
def encPublicKey (pk : PublicKey) : Bytes := encDigest pk.root ++ encDigest pk.parameter

/-- A 32-byte seed as the proofs' seed. -/
def decSeed (s : Vector UInt8 32) : MasterSeed := ofBytes 32 s.toList

/-- A 32-byte message as the proofs' message. -/
def decMessage (m : Vector UInt8 MSG_LEN) : Message := ofBytes 32 m.toList

/-- The proofs' message as its 32 bytes. -/
def encMessage (m : Message) : Bytes := le 32 m.toNat

/-- A leaf index as the proofs' leaf index. -/
def decIndex (e : Fin (2 ^ H)) : LeafIndex := ⟨e.val, e.isLt⟩

/-- A signature as its 1,894 bytes: the leaf index, the randomizer, the chain values, the path. -/
def encSignature (s : Generic.Signature) : Bytes :=
  le 4 s.leafIndex.val ++ encDigest s.randomizer ++ (List.ofFn s.chainValues).flatMap encDigest ++
    (List.ofFn s.authenticationPath).flatMap encDigest

/-- Bytes as a signature: the inverse of `encSignature` on the 1,894-byte strings. -/
def decSignature (b : Bytes) : Generic.Signature where
  leafIndex := ⟨ofLe (b.take 4) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
  randomizer := decDigest ((b.drop 4).take N)
  chainValues i := decDigest ((chunks ((b.drop (4 + N)).take (V * N)) N).getD i.val [])
  authenticationPath z := decDigest ((chunks (b.drop (4 + N + V * N)) N).getD z.val [])

/-! ## Hash values -/

theorem encDigest_length (d : Digest) : (encDigest d).length = N := le_length _ _

theorem encDigest_eq (d : Digest) : encDigest d = littleEndianBytes 18 d :=
  (littleEndianBytes_eq 18 d).symm

theorem encDigest_injective : Function.Injective encDigest := fun _ _ h ↦ le_toNat_inj h

theorem encDigest_decDigest {l : Bytes} (h : l.length = N) : encDigest (decDigest l) = l :=
  le_ofBytes h

theorem decDigest_encDigest (d : Digest) : decDigest (encDigest d) = d := ofBytes_le 18 d

theorem encMessage_eq (m : Message) : encMessage m = littleEndianBytes 32 m :=
  (littleEndianBytes_eq 32 m).symm

theorem encMessage_decMessage (m : Vector UInt8 MSG_LEN) : encMessage (decMessage m) = m.toList :=
  le_ofBytes (by rw [Vector.length_toList]; rfl)

theorem pad_encDigest (d : Digest) : pad (encDigest d) = padDigest d := by
  simp [pad, padDigest, encDigest_eq, PAD, HashSig.littleEndianBytes]

theorem le_zero_eq (n : ℕ) : le n 0 = List.replicate n 0 := by
  simp [le, List.map_const']

theorem adrs_eq (tag step hi lo : ℕ) (htag : tag < 32) (hstep : step < 8) :
    adrs tag hi lo step = addressBytes (tweakFields tag step hi lo) := by
  have h4 := littleEndianBytes_eq 4 (BitVec.ofNat 32 lo)
  have h3 := littleEndianBytes_eq 3 (BitVec.ofNat 24 hi)
  have h1 := littleEndianBytes_eq 1 (BitVec.ofNat 3 step ++ BitVec.ofNat 5 tag)
  have h8 := littleEndianBytes_eq 8 (0 : BitVec 64)
  simp only [addressBytes, tweakFields]
  rw [h4, h3, h1, h8]
  simp only [adrs, BitVec.toNat_ofNat, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
    show (2 : ℕ) ^ 32 = 256 ^ 4 by norm_num, show (2 : ℕ) ^ 24 = 256 ^ 3 by norm_num, le_mod,
    le_mod, Nat.mod_eq_of_lt (show step < 2 ^ 3 by omega), Nat.mod_eq_of_lt (show tag < 2 ^ 5 by omega),
    Nat.shiftLeft_eq]
  congr 3
  ring

/-! ## The hash -/

theorem digestBytes_length (d : Keccak.Digest256) : (Keccak.digestBytes d).length = 32 := by
  simp [Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]

/-- The proofs' hash `H` read as the spec's 32 bytes. -/
theorem le_keccakHash (σ : Equiv.Perm KeccakState) (input : HashInput) :
    le 32 (keccakHash (m := Id) (idπ σ) input).toNat =
      runFixed σ (keccak256 input) := by
  simp only [keccakHash, keccak256, runFixed_map, runFixed_keccak256With, id_map]
  rw [BitVec.toNat_ofNat, show (2 : ℕ) ^ 256 = 256 ^ 32 by norm_num, le_mod]
  exact le_ofLe_of_length (digestBytes_length _)

/-- The spec's hash under a fixed permutation is the encoding of the proofs'. -/
theorem runFixed_th_enc (σ : Equiv.Perm KeccakState) (P : PublicParameter) (fields : TweakFields)
    (payload : HashInput) :
    runFixed σ (th (encDigest P) (addressBytes fields) payload) =
      encDigest (Generic.th (m := Id) (idπ σ) P fields payload) := by
  simp only [th, runFixed_map, Generic.th, thInput, hasherInput, id_bind, id_pure, pad_encDigest]
  rw [← le_keccakHash, take_le (by decide : N ≤ 32)]
  simp only [encDigest, truncateHash, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [show (2 : ℕ) ^ digestBits = 256 ^ N by decide, le_mod]

end leanXmss.Spec
