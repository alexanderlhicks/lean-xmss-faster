module

public import Proof.Spec.BridgeTree

@[expose] public section

/-!
# Key generation, spec and proofs

Under a fixed permutation the spec's key generation (`Scheme/Spec.lean`) returns the encoding of
the proofs' public key, and the spec's secret key of the proofs' key (`encSecretKey`): the scheme
seed `S`, the public parameter, the root, and the levels from `CACHED` up of the proofs' tree.
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

/-- Node `j` of level `z` of the proofs' tree of scheme seed `s` and parameter `P`, in `Id`. -/
abbrev treeAt (P : PublicParameter) (s : MasterSeed) (z j : ℕ) : Digest :=
  treeNode (m := Id) (idπ σ) P s z j

theorem treeAt_succ (P : PublicParameter) (s : MasterSeed) (z j : ℕ) :
    treeAt σ P s (z + 1) j = tweakableHash (idπ σ) P (.node (z + 1) j)
      (nodePayload (treeAt σ P s z (2 * j)) (treeAt σ P s z (2 * j + 1))) := rfl

theorem treeAt_zero (P : PublicParameter) (s : MasterSeed) (key : LeafIndex) :
    treeAt σ P s 0 key.val = leafHash (idπ σ) P key (oneTimePublicKey (m := Id) (idπ σ) P key s) := by
  have hk : (⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩ : LeafIndex) = key :=
    Fin.ext (Nat.mod_eq_of_lt key.isLt)
  show (do
      let key : LeafIndex := ⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash (idπ σ) P key (← oneTimePublicKey (idπ σ) P key s) : Id Digest) = _
  rw [hk]
  rfl

/-- The spec's leaves of the proofs' one-time keys from leaf `first` on. -/
theorem runFixed_leaves (P : PublicParameter) (s : MasterSeed) (first len : ℕ)
    (h : first + len ≤ 2 ^ H) :
    (List.range len).map (fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) (first + j))) =
      (List.range len).map (fun j ↦ encDigest (treeAt σ P s 0 (first + j))) := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hlt : first + j < lifetime := by
    have := List.mem_range.mp hj
    show first + j < 2 ^ 32
    have : (2 : ℕ) ^ H = 2 ^ 32 := rfl
    omega
  have := runFixed_wotsPk σ P s ⟨first + j, hlt⟩
  rw [← treeAt_zero] at this
  exact this

/-- The levels `0` to `H` of the proofs' tree, encoded, as the spec lists them. -/
def levelsOf (P : PublicParameter) (s : MasterSeed) : List (List Bytes) :=
  (List.range (H + 1)).map fun z ↦
    (List.range (2 ^ H / 2 ^ z)).map fun j ↦ encDigest (treeAt σ P s z (0 / 2 ^ z + j))

/-- The spec's secret key of the proofs' secret key. -/
def encSecretKey (sk : Generic.SecretKey) : SecretKey :=
  let s := schemeSeedOf (m := Id) (idπ σ) sk.keySeed
  ⟨le 32 s.toNat, encDigest sk.parameter, encDigest (treeAt σ sk.parameter s H 0),
    (levelsOf σ sk.parameter s).drop CACHED⟩

theorem seed_toList (seed : Vector UInt8 32) : seed.toList = littleEndianBytes 32 (decSeed seed) := by
  rw [le32_eq]
  exact (le_ofBytes (by simp)).symm

theorem tag_eq : TAG = seedTag := by decide +kernel

theorem runFixed_schemeSeed (seed : Vector UInt8 32) :
    runFixed σ (schemeSeed seed.toList) =
      le 32 (schemeSeedOf (m := Id) (idπ σ) (decSeed seed)).toNat := by
  rw [schemeSeed, schemeSeedOf, le_keccakHash, tag_eq, seed_toList]

theorem runFixed_parameter (s : MasterSeed) :
    runFixed σ (parameter (le 32 s.toNat)) = encDigest (publicParameterOf (m := Id) (idπ σ) s) := by
  have h0 : List.replicate N (0 : UInt8) = encDigest 0 := by
    show _ = le N 0
    rw [le_zero_eq]
  rw [parameter, h0, adrs_eq PARAMETER 0 0 0 (by decide) (by decide), ← le32_eq,
    show le 4 0 = littleEndianBytes 4 (BitVec.ofNat 32 0) by
      rw [littleEndianBytes_eq, BitVec.toNat_ofNat],
    show le 4 (2 ^ H - 1) = littleEndianBytes 4 (BitVec.ofNat 32 (lifetime - 1)) by
      rw [littleEndianBytes_eq, BitVec.toNat_ofNat]; rfl,
    runFixed_th_enc]
  rfl

theorem runFixed_levels (P : PublicParameter) (s : MasterSeed) :
    runFixed σ (merkle (encDigest P) 0 H
        ((List.range (2 ^ H)).map fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) j))) =
      levelsOf σ P s := by
  have hl := runFixed_leaves σ P s 0 (2 ^ H) (by omega)
  simp only [Nat.zero_add] at hl
  rw [hl]
  exact runFixed_merkle σ P (treeAt σ P s) (treeAt_succ σ P s) 0 (2 ^ H) H (dvd_zero _) _
    (by simp only [Nat.zero_add])

theorem levelsOf_getD (P : PublicParameter) (s : MasterSeed) {z j : ℕ} (hz : z ≤ H)
    (hj : j < 2 ^ H / 2 ^ z) :
    ((levelsOf σ P s).getD z []).getD j [] = encDigest (treeAt σ P s z j) := by
  simp [levelsOf, List.getD_eq_getElem?_getD, show z < H + 1 by omega, hj]

/-- **Key generation**: under a fixed permutation the spec's keys of a seed are the encodings of
the proofs' keys of the decoded seed. -/
theorem runFixed_keygen (seed : Vector UInt8 32) :
    runFixed σ (keygen seed.toList) =
      (encPublicKey (keygenFromSeed (m := Id) (idπ σ) (decSeed seed)).1,
        encSecretKey σ (keygenFromSeed (m := Id) (idπ σ) (decSeed seed)).2) := by
  simp only [keygen, runFixed_bind, runFixed_pure, runFixed_mapM, runFixed_schemeSeed,
    runFixed_parameter, runFixed_levels]
  rw [levelsOf_getD σ _ _ le_rfl (by simp)]
  rfl

end leanXmss.Spec
