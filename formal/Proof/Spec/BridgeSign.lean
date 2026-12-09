module

public import Proof.Spec.BridgeKeygen

@[expose] public section

/-!
# Signing, spec and proofs

Under a fixed permutation the spec's signer, with the spec's secret key of a proofs' secret key,
returns the encoding of what the proofs' signer returns, at every leaf index and message.
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

/-! ## The sibling's index -/

theorem xor_one_div_two_pow (q : ℕ) {k : ℕ} (hk : 0 < k) : Nat.xor q 1 / 2 ^ k = q / 2 ^ k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  show (q ^^^ 1) / 2 = q / 2
  rw [Nat.xor_div_two]
  simp

/-- Below the cached levels the sibling lies in the subtree of `2^CACHED` leaves from `first`. -/
theorem sibling_low (e z : ℕ) (hz : z < CACHED) :
    e / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z ≤ Nat.xor (e / 2 ^ z) 1 ∧
      Nat.xor (e / 2 ^ z) 1 - e / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z < 2 ^ CACHED / 2 ^ z := by
  have hk : 0 < CACHED - z := by omega
  have hpow : (2 : ℕ) ^ CACHED = 2 ^ z * 2 ^ (CACHED - z) := by
    rw [← pow_add]; congr 1; omega
  have hM : 0 < 2 ^ (CACHED - z) := by positivity
  have hfirst : e / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z =
      e / 2 ^ z / 2 ^ (CACHED - z) * 2 ^ (CACHED - z) := by
    rw [hpow, ← Nat.div_div_eq_div_mul, show e / 2 ^ z / 2 ^ (CACHED - z) * (2 ^ z * 2 ^ (CACHED - z)) =
      e / 2 ^ z / 2 ^ (CACHED - z) * 2 ^ (CACHED - z) * 2 ^ z by ring,
      Nat.mul_div_cancel _ (by positivity)]
  have hx := xor_one_div_two_pow (e / 2 ^ z) hk
  have hdm := Nat.div_add_mod (Nat.xor (e / 2 ^ z) 1) (2 ^ (CACHED - z))
  have hlt := Nat.mod_lt (Nat.xor (e / 2 ^ z) 1) hM
  rw [hfirst, hpow, Nat.mul_div_cancel_left _ (by positivity), ← hx]
  constructor
  · rw [mul_comm]; omega
  · rw [mul_comm]; omega

/-- From the cached levels up the sibling is a node of its level. -/
theorem sibling_high (e z : ℕ) (he : e < 2 ^ H) (hz : z < H) :
    Nat.xor (e / 2 ^ z) 1 < 2 ^ H / 2 ^ z := by
  have hpow : (2 : ℕ) ^ H = 2 ^ z * (2 * 2 ^ (H - z - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
  have hq : e / 2 ^ z < 2 * 2 ^ (H - z - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact he
  have hx := xor_one_div_two_pow (e / 2 ^ z) (k := 1) (by omega)
  rw [pow_one] at hx
  omega

/-! ## The path -/

theorem getD_drop {α : Type} (l : List α) (n i : ℕ) (d : α) : (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD_eq_getElem?_getD]

theorem treePath_id (P : PublicParameter) (s : MasterSeed) (key : LeafIndex) :
    treePath (m := Id) (idπ σ) P s key =
      fun z ↦ treeAt σ P s z.val (Nat.xor (key.val / 2 ^ z.val) 1) := by
  simp only [treePath, sequenceFin_id]

theorem runFixed_path (sk : Generic.SecretKey) (key : LeafIndex) :
    runFixed σ (path (encSecretKey σ sk) key.val) =
      (List.ofFn (treePath (m := Id) (idπ σ) sk.parameter (schemeSeedOf (m := Id) (idπ σ) sk.keySeed)
        key)).map encDigest := by
  set s := schemeSeedOf (m := Id) (idπ σ) sk.keySeed
  set P := sk.parameter
  have hkey : key.val < 2 ^ H := key.isLt
  have hfirst : key.val / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED ≤ 2 ^ H := by
    show key.val / 1024 * 1024 + 1024 ≤ 2 ^ 32
    have : key.val < 2 ^ 32 := hkey
    omega
  simp only [path, runFixed_bind, runFixed_pure, runFixed_mapM]
  rw [show (encSecretKey σ sk).P = encDigest P from rfl,
    show (encSecretKey σ sk).S = le 32 s.toNat from rfl,
    runFixed_leaves σ P s _ _ hfirst,
    runFixed_merkle σ P (treeAt σ P s) (treeAt_succ σ P s) _ (2 ^ CACHED) CACHED
      (Dvd.intro_left _ rfl) _ rfl,
    List.map_ofFn, treePath_id]
  refine map_range_eq_ofFn (n := logLifetime) _ _ fun z ↦ ?_
  have hz : z.val < H := z.isLt
  split
  · next hlow =>
    obtain ⟨h1, h2⟩ := sibling_low key.val z.val hlow
    have h1' : key.val / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z.val ≤ key.val / 2 ^ z.val ^^^ 1 := h1
    have h2' : (key.val / 2 ^ z.val ^^^ 1) - key.val / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z.val <
      2 ^ CACHED / 2 ^ z.val := h2
    simp [List.getD_eq_getElem?_getD, show z.val < CACHED + 1 by omega, h2', Nat.add_sub_cancel' h1']
  · next hhigh =>
    have hx := sibling_high key.val z.val hkey hz
    rw [show (encSecretKey σ sk).upper = (levelsOf σ P s).drop CACHED from rfl, getD_drop,
      show CACHED + (z.val - CACHED) = z.val by omega, levelsOf_getD σ P s (by omega) hx]
    rfl

/-! ## Signing -/

theorem runFixed_randomizerBase (P : PublicParameter) (s : MasterSeed) (key : LeafIndex)
    (msg : Message) :
    ofLe (runFixed σ (th (encDigest P) (adrs RANDOMIZER 0 key.val) (le 32 s.toNat ++ encMessage msg))) =
      (Generic.th (m := Id) (idπ σ) P (tweakFields 7 0 0 key)
        (littleEndianBytes 32 s ++ littleEndianBytes 32 msg)).toNat := by
  rw [adrs_eq RANDOMIZER 0 0 key.val (by decide) (by decide), ← le32_eq, encMessage_eq,
    runFixed_th_enc, encDigest, ofLe_le, Nat.mod_eq_of_lt]
  · rfl
  · rw [show (256 : ℕ) ^ N = 2 ^ digestBits by decide]
    exact BitVec.isLt _

theorem otsSign_id (P : PublicParameter) (key : LeafIndex) (s : MasterSeed) (msg : Message) :
    otsSign (m := Id) (idπ σ) P key s msg =
      (firstCodeword σ P key msg (Generic.th (m := Id) (idπ σ) P (tweakFields 7 0 0 key)
        (littleEndianBytes 32 s ++ littleEndianBytes 32 msg)) randomizerAttemptLimit 0).map fun rd ↦
          (rd.1, openChains σ P key s (digestDigits rd.2)) := by
  simp only [otsSign, id_bind]
  exact otsSignFrom_id σ _ _ _ _ _ _ _

theorem runFixed_values (P : PublicParameter) (s : MasterSeed) (key : LeafIndex) (d : Digest) :
    ((List.range V).map fun i ↦ runFixed σ (chain (encDigest P) key.val i
        (runFixed σ (secret (encDigest P) (le 32 s.toNat) key.val i)) 0
        ((digits (encDigest d)).getD i 0))) =
      (List.ofFn (openChains σ P key s (digestDigits d))).map encDigest := by
  rw [List.map_ofFn]
  refine map_range_eq_ofFn (n := chainCount) _ _ fun ci ↦ ?_
  have hd := (digestDigits d ci : WinternitzDigit).isLt
  rw [runFixed_secret, getD_digits_encDigest,
    runFixed_chain' σ P key ci _ 0 _ (digestDigits d ci : WinternitzDigit).val (by omega)
      (by show _ ≤ 3; have : (digestDigits d ci : WinternitzDigit).val < 4 := hd; omega)]
  rfl

theorem flatten_map_encDigest {n : ℕ} (f : Fin n → Digest) :
    ((List.ofFn f).map encDigest).flatten = (List.ofFn f).flatMap encDigest := by
  rw [List.flatMap_def]

/-- **Signing**: under a fixed permutation the spec's signer, with the spec's key of a proofs' key,
returns the encoding of the proofs' signature. -/
theorem runFixed_sign_enc (sk : Generic.SecretKey) (key : LeafIndex) (msg : Message) :
    runFixed σ (sign (encSecretKey σ sk) key.val (encMessage msg)) =
      Option.map encSignature (KeyGenerationAndSigning.sign (m := Id) (idπ σ) sk key msg) := by
  set s := schemeSeedOf (m := Id) (idπ σ) sk.keySeed
  set P := sk.parameter
  have hcond : ¬((encMessage msg).length ≠ MSG_LEN ∨ 2 ^ H ≤ key.val) := by
    have : key.val < 2 ^ H := key.isLt
    simp only [encMessage, le_length, MSG_LEN]
    omega
  rw [sign, ite_eq_right hcond]
  simp only [runFixed_bind, runFixed_map]
  rw [show (encSecretKey σ sk).P = encDigest P from rfl,
    show (encSecretKey σ sk).S = le 32 s.toNat from rfl, runFixed_randomizerBase,
    show ATTEMPTS = randomizerAttemptLimit from rfl, runFixed_search]
  simp only [KeyGenerationAndSigning.sign, signWithSchemeSeed, id_bind]
  rw [otsSign_id]
  rcases firstCodeword σ P key msg _ randomizerAttemptLimit 0 with _ | ⟨r, d⟩
  · simp only [Option.map_none, runFixed_pure]
    rfl
  · simp only [Option.map_some, runFixed_bind, runFixed_mapM, runFixed_pure]
    rw [runFixed_values, runFixed_path]
    simp only [id_pure, Option.map_some, encSignature, flatten_map_encDigest]
    rfl

end leanXmss.Spec
