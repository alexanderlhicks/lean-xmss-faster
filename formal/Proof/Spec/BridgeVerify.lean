module

public import Proof.Spec.BridgeSign

@[expose] public section

/-!
# Verification, spec and proofs

Under a fixed permutation the spec's verifier, on the encodings of a proofs' public key, message
and signature, returns what the proofs' verifier returns (`runFixed_verify_enc`); every string of
`SIG` bytes is the encoding of its decoding (`encSignature_decSignature`), and the spec's verifier
rejects every other length (`verify_length`).
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

/-! ## The layout of a signature -/

theorem flatMap_encDigest_length {n : ℕ} (f : Fin n → Digest) :
    ((List.ofFn f).flatMap encDigest).length = n * N := by
  simp [List.length_flatMap, encDigest_length, List.sum_ofFn]

theorem chunks_flatMap_encDigest {n : ℕ} (f : Fin n → Digest) :
    chunks ((List.ofFn f).flatMap encDigest) N = (List.ofFn f).map encDigest :=
  toChunks_flatMap N (by decide) encDigest encDigest_length _

theorem encSignature_length (sig : Generic.Signature) : (encSignature sig).length = SIG := by
  simp only [encSignature, List.length_append, le_length, encDigest_length,
    flatMap_encDigest_length]
  rfl

theorem take_encSignature (sig : Generic.Signature) : (encSignature sig).take 4 = le 4 sig.leafIndex.val := by
  simp only [encSignature, List.append_assoc]
  exact List.take_left' (le_length _ _)

theorem drop_encSignature (sig : Generic.Signature) :
    (encSignature sig).drop 4 = encDigest sig.randomizer ++
      ((List.ofFn sig.chainValues).flatMap encDigest ++
        (List.ofFn sig.authenticationPath).flatMap encDigest) := by
  simp only [encSignature, List.append_assoc]
  exact List.drop_left' (le_length _ _)

theorem randomizer_encSignature (sig : Generic.Signature) :
    ((encSignature sig).drop 4).take N = encDigest sig.randomizer := by
  rw [drop_encSignature]
  exact List.take_left' (encDigest_length _)

theorem values_encSignature (sig : Generic.Signature) :
    ((encSignature sig).drop (4 + N)).take (V * N) = (List.ofFn sig.chainValues).flatMap encDigest := by
  rw [← List.drop_drop, drop_encSignature, List.drop_left' (encDigest_length _)]
  exact List.take_left' (flatMap_encDigest_length _)

theorem path_encSignature (sig : Generic.Signature) :
    (encSignature sig).drop (4 + N + V * N) = (List.ofFn sig.authenticationPath).flatMap encDigest := by
  rw [← List.drop_drop, ← List.drop_drop, drop_encSignature, List.drop_left' (encDigest_length _)]
  exact List.drop_left' (flatMap_encDigest_length _)

theorem ofLe_take_encSignature (sig : Generic.Signature) :
    ofLe ((encSignature sig).take 4) = sig.leafIndex.val := by
  rw [take_encSignature, ofLe_le, Nat.mod_eq_of_lt]
  exact sig.leafIndex.isLt.trans_le (by decide)

/-- A list on `Fin n` as a list on `0 … n - 1`. -/
theorem ofFn_map_eq_range {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → β) (d : α) :
    (List.ofFn f).map g = (List.range n).map fun i ↦ g (if h : i < n then f ⟨i, h⟩ else d) := by
  rw [List.map_ofFn]
  exact (map_range_eq_ofFn _ _ fun i ↦ by simp [i.isLt]).symm

/-! ## Verification -/

theorem encDigest_beq (a b : Digest) : (encDigest a == encDigest b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact encDigest_injective.eq_iff

theorem runFixed_ends (P : Digest) (key : LeafIndex) (d : Digest) (cv : ChainIndex → Digest) :
    runFixed σ (((List.ofFn cv).map encDigest).zipIdx.mapM fun (value, i) ↦
        chain (encDigest P) key.val i value ((digits (encDigest d)).getD i 0) (W - 1)) =
      (List.ofFn fun ci ↦ recoverChain (m := Id) (idπ σ) P key ci (digestDigits d ci) (cv ci)).map
        encDigest := by
  rw [ofFn_map_eq_range cv encDigest 0, zipIdx_map_range, runFixed_mapM, List.map_map, List.map_ofFn]
  refine map_range_eq_ofFn (n := chainCount) _ _ fun ci ↦ ?_
  have hd := (digestDigits d ci : WinternitzDigit).isLt
  simp only [Function.comp_apply, ci.isLt, ↓reduceDIte]
  rw [getD_digits_encDigest,
    runFixed_chain' σ P key ci _ _ _ (chainLength - 1 - (digestDigits d ci : WinternitzDigit).val)
      (by show 3 = _ + (3 - _); have : (digestDigits d ci : WinternitzDigit).val < 4 := hd; omega)
      (by decide)]
  rfl

theorem runFixed_leaf (P : Digest) (key : LeafIndex) (f : ChainIndex → Digest) :
    runFixed σ (leaf (encDigest P) key.val ((List.ofFn f).map encDigest)) =
      encDigest (leafHash (idπ σ) P key f) := by
  rw [leaf, adrs_eq LEAF 0 0 key.val (by decide) (by decide), flatMap_pad_encDigest, runFixed_th_enc]
  rfl

theorem runFixed_climb_path (P : Digest) (key : LeafIndex) (path : Fin logLifetime → Digest)
    (v : Digest) :
    runFixed σ (climb (encDigest P) (encDigest v) key.val ((List.ofFn path).map encDigest)) =
      encDigest (treeFold (m := Id) (idπ σ) P key path logLifetime v) := by
  rw [ofFn_map_eq_range path encDigest 0]
  exact runFixed_climb σ P key.val _ v logLifetime

/-- **Verification**: under a fixed permutation the spec's verifier on encodings is the proofs'
verifier. -/
theorem runFixed_verify_enc (pk : PublicKey) (msg : Message) (sig : Generic.Signature) :
    runFixed σ (verify (encPublicKey pk) (encMessage msg) (encSignature sig)) =
      Verification.verify (m := Id) (idπ σ) pk msg sig := by
  have hcond : ¬((encPublicKey pk).length ≠ 2 * N ∨ (encMessage msg).length ≠ MSG_LEN ∨
      (encSignature sig).length ≠ SIG) := by
    simp only [encPublicKey, List.length_append, encDigest_length, encMessage, le_length,
      encSignature_length]
    decide
  have hroot : (encPublicKey pk).take N = encDigest pk.root := List.take_left' (encDigest_length _)
  have hP : (encPublicKey pk).drop N = encDigest pk.parameter := List.drop_left' (encDigest_length _)
  rw [verify, ite_eq_right hcond]
  simp only [runFixed_bind, hroot, hP, ofLe_take_encSignature, randomizer_encSignature,
    runFixed_digest, values_encSignature, chunks_flatMap_encDigest, path_encSignature]
  simp only [Verification.verify, otsLeaf, id_bind]
  unfold Codeword.decode
  by_cases hv : Codeword.Valid (messageDigest (m := Id) (idπ σ) pk.parameter sig.leafIndex msg
    sig.randomizer)
  · have hv' : ¬(digits (encDigest (messageDigest (m := Id) (idπ σ) pk.parameter sig.leafIndex msg
        sig.randomizer))).sum ≠ T := fun h ↦ h ((valid_iff _).mpr hv)
    rw [ite_eq_right hv', ite_eq_left hv]
    simp only [runFixed_bind, runFixed_pure, runFixed_ends, id_pure, sequenceFin_id]
    rw [runFixed_leaf, runFixed_climb_path, encDigest_beq]
  · have hv' : (digits (encDigest (messageDigest (m := Id) (idπ σ) pk.parameter sig.leafIndex msg
        sig.randomizer))).sum ≠ T := fun h ↦ hv ((valid_iff _).mp h)
    rw [ite_eq_left hv', ite_eq_right hv]
    simp
    rfl

end leanXmss.Spec
