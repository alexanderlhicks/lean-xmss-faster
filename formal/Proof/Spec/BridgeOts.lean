module

public import Proof.Spec.Codec
public import Proof.Spec.Lists

@[expose] public section

/-!
# The one-time signature, spec and proofs

Under a fixed permutation the spec's chains, one-time public keys, digits and randomizer search
(`Scheme/Spec.lean`) are the encodings of the proofs' (`Proof/Generic/Definitions.lean`, in `Id`).
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

theorem le16_eq (i : ℕ) : littleEndianBytes 16 (BitVec.ofNat 128 i) = le 16 i := by
  rw [littleEndianBytes_eq, BitVec.toNat_ofNat, show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num, le_mod]

theorem le32_eq (s : MasterSeed) : littleEndianBytes 32 s = le 32 s.toNat := littleEndianBytes_eq 32 s

/-! ## Chains -/

theorem runFixed_chainStep (P : Digest) (key : LeafIndex) (ci : ChainIndex) (j : ℕ)
    (hj : j < chainLength - 1) (w : Digest) :
    runFixed σ (th (encDigest P) (adrs CHAIN 0 key.val j) (pad (encDigest w) ++ le 16 ci.val)) =
      encDigest (tweakableHash (idπ σ) P (.chain key ⟨j, hj⟩) (chainPayload ci w)) := by
  have hj' : j < 3 := hj
  rw [adrs_eq CHAIN j 0 key.val (by decide) (by omega), pad_encDigest, ← le16_eq, runFixed_th_enc]
  rfl

theorem runFixed_chain (P : Digest) (key : LeafIndex) (ci : ChainIndex) (v : Digest) (start : ℕ) :
    ∀ steps : ℕ, start + steps ≤ chainLength - 1 →
      runFixed σ (chain (encDigest P) key.val ci.val (encDigest v) start (start + steps)) =
        encDigest (chainWalk (idπ σ) P key ci start steps v)
  | 0, _ => by simp [chain, chainWalk, walkChain]; rfl
  | steps + 1, h => by
    have ih := runFixed_chain P key ci v start steps (by omega)
    simp only [chain, runFixed_foldlM] at ih ⊢
    rw [show start + steps - start = steps by omega] at ih
    rw [show start + (steps + 1) - start = steps + 1 by omega, List.range'_concat, List.foldl_append,
      ih, List.foldl_cons, List.foldl_nil, Nat.one_mul,
      runFixed_chainStep σ P key ci (start + steps) (by omega)]
    have hlt : start + steps < chainLength - 1 := by omega
    simp only [chainWalk, walkChain, id_bind, hlt, ↓reduceDIte]

/-- `runFixed_chain` with the last position given. -/
theorem runFixed_chain' (P : Digest) (key : LeafIndex) (ci : ChainIndex) (v : Digest)
    (start stop steps : ℕ) (hstop : stop = start + steps) (h : stop ≤ chainLength - 1) :
    runFixed σ (chain (encDigest P) key.val ci.val (encDigest v) start stop) =
      encDigest (chainWalk (idπ σ) P key ci start steps v) := by
  subst hstop; exact runFixed_chain σ P key ci v start steps h

/-! ## One-time public keys -/

theorem runFixed_secret (P : Digest) (s : MasterSeed) (key : LeafIndex) (ci : ChainIndex) :
    runFixed σ (secret (encDigest P) (le 32 s.toNat) key.val ci.val) =
      encDigest (otsSecrets (m := Id) (idπ σ) P key s ci) := by
  rw [secret, adrs_eq PRF 0 ci.val key.val (by decide) (by decide), ← le32_eq, runFixed_th_enc]
  simp only [otsSecrets, sequenceFin_id]
  rfl

/-- The one-time public key in `Id`: the chain ends. -/
theorem oneTimePublicKey_id (P : Digest) (key : LeafIndex) (s : MasterSeed) :
    oneTimePublicKey (m := Id) (idπ σ) P key s =
      fun ci ↦ chainWalk (idπ σ) P key ci 0 (chainLength - 1) (otsSecrets (m := Id) (idπ σ) P key s ci) := by
  simp only [oneTimePublicKey, id_bind, sequenceFin_id]

theorem flatMap_pad_encDigest {n : ℕ} (f : Fin n → Digest) :
    ((List.ofFn f).map encDigest).flatMap pad = digestsPayload f := by
  simp only [digestsPayload, List.flatMap_map, pad_encDigest]

theorem runFixed_wotsPk (P : Digest) (s : MasterSeed) (key : LeafIndex) :
    runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) key.val) =
      encDigest (leafHash (idπ σ) P key (oneTimePublicKey (m := Id) (idπ σ) P key s)) := by
  simp only [wotsPk, runFixed_bind, runFixed_mapM]
  have hends : ((List.range V).map fun i ↦ runFixed σ
      (chain (encDigest P) key.val i (runFixed σ (secret (encDigest P) (le 32 s.toNat) key.val i)) 0
        (W - 1))) = (List.ofFn (oneTimePublicKey (m := Id) (idπ σ) P key s)).map encDigest := by
    rw [List.map_ofFn]
    refine map_range_eq_ofFn (n := chainCount) _ _ fun ci ↦ ?_
    rw [runFixed_secret, runFixed_chain' σ P key ci _ 0 (W - 1) (chainLength - 1)
      (by decide) (by decide), oneTimePublicKey_id]
    rfl
  rw [hends, leaf, adrs_eq LEAF 0 0 key.val (by decide) (by decide), flatMap_pad_encDigest,
    runFixed_th_enc]
  rfl

/-! ## Digits -/

theorem digestDigits_val {n : ℕ} (d : Digest) (i : Fin n) :
    (digestDigits d i).val = d.toNat / 4 ^ i.val % 4 := by
  show (d.extractLsb' (2 * i.val) 2).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem digits_encDigest (d : Digest) :
    digits (encDigest d) = List.ofFn fun i : ChainIndex ↦ (digestDigits d i : WinternitzDigit).val := by
  refine map_range_eq_ofFn (n := chainCount) _ _ fun i ↦ ?_
  have hi : i.val < 72 := i.isLt
  rw [digestDigits_val, encDigest, getD_eq_getElem' (by rw [le_length]; simp only [N]; omega)]
  simp only [le, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat', Nat.toUInt8_eq]
  set q := i.val / 4
  set r := i.val % 4
  have hqr : i.val = 4 * q + r := (Nat.div_add_mod _ _).symm
  have hr : r < 4 := Nat.mod_lt _ (by norm_num)
  rw [hqr, pow_add, pow_mul, show (4 : ℕ) ^ 4 = 256 by norm_num, ← Nat.div_div_eq_div_mul]
  generalize d.toNat / 256 ^ q = y
  interval_cases r <;> simp <;> omega

theorem sum_digits_encDigest (d : Digest) :
    (digits (encDigest d)).sum = digitSum (digestDigits d : Encoding) := by
  rw [digits_encDigest, List.sum_ofFn, digitSum]

theorem valid_iff (d : Digest) : (digits (encDigest d)).sum = T ↔ Codeword.Valid d := by
  rw [sum_digits_encDigest]
  rfl

theorem getD_digits_encDigest (d : Digest) (ci : ChainIndex) :
    (digits (encDigest d)).getD ci.val 0 = (digestDigits d ci : WinternitzDigit).val := by
  rw [digits_encDigest, getD_eq_getElem' (by simp), List.getElem_ofFn]

/-! ## The randomizer search -/

/-- The proofs' randomizer search alone: the first trial `base + t` whose message digest is a
codeword, with the digest. -/
def firstCodeword (P : PublicParameter) (key : LeafIndex) (message : Message) (base : Randomizer) :
    ℕ → ℕ → Option (Randomizer × Digest)
  | 0, _ => none
  | a + 1, t =>
    if Codeword.Valid (messageDigest (m := Id) (idπ σ) P key message (base + BitVec.ofNat digestBits t))
    then some (base + BitVec.ofNat digestBits t,
      messageDigest (m := Id) (idπ σ) P key message (base + BitVec.ofNat digestBits t))
    else firstCodeword P key message base a (t + 1)

/-- The chains of key `key` opened to the digits `enc`. -/
def openChains (P : PublicParameter) (key : LeafIndex) (s : MasterSeed) (enc : Encoding) :
    ChainIndex → Digest :=
  fun ci ↦ chainWalk (idπ σ) P key ci 0 (enc ci).val (otsSecrets (m := Id) (idπ σ) P key s ci)

theorem otsSignFrom_id (P : PublicParameter) (key : LeafIndex) (s : MasterSeed) (message : Message)
    (base : Randomizer) : ∀ a t : ℕ,
    otsSignFrom (m := Id) (idπ σ) P key s message base a t =
      (firstCodeword σ P key message base a t).map fun rd ↦
        (rd.1, openChains σ P key s (digestDigits rd.2))
  | 0, _ => rfl
  | a + 1, t => by
    simp only [otsSignFrom, id_bind, firstCodeword]
    unfold Codeword.decode
    split_ifs with hv
    · simp only [Option.map_some, sequenceFin_id]
      rfl
    · exact otsSignFrom_id P key s message base a (t + 1)

theorem runFixed_digest (P : Digest) (key : LeafIndex) (message : Message) (r : Randomizer) :
    runFixed σ (digest (encDigest P) key.val (encMessage message) (encDigest r)) =
      encDigest (messageDigest (m := Id) (idπ σ) P key message r) := by
  rw [digest, adrs_eq MESSAGE 0 0 key.val (by decide) (by decide), pad_encDigest, encMessage_eq,
    runFixed_th_enc]
  rfl

theorem le_randomizer (base : Randomizer) (t : ℕ) :
    le N ((base.toNat + t) % 2 ^ (8 * N)) = encDigest (base + BitVec.ofNat digestBits t) := by
  rw [encDigest, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  rfl

theorem runFixed_search (P : Digest) (key : LeafIndex) (message : Message) (base : Randomizer) :
    ∀ a t : ℕ,
    runFixed σ (search (encDigest P) key.val (encMessage message) base.toNat a t) =
      (firstCodeword σ P key message base a t).map fun rd ↦
        (encDigest rd.1, digits (encDigest rd.2))
  | 0, _ => by simp [search, firstCodeword]
  | a + 1, t => by
    simp only [search, runFixed_bind, le_randomizer, runFixed_digest, firstCodeword]
    by_cases hv : Codeword.Valid (messageDigest (m := Id) (idπ σ) P key message
      (base + BitVec.ofNat digestBits t))
    · rw [ite_eq_left hv]
      simp only [(valid_iff _).mpr hv, ↓reduceIte, runFixed_pure, Option.map_some]
    · have hv' : ¬(digits (encDigest (messageDigest (m := Id) (idπ σ) P key message
          (base + BitVec.ofNat digestBits t)))).sum = T := fun h ↦ hv ((valid_iff _).mp h)
      simp only [hv', hv, ↓reduceIte]
      exact runFixed_search P key message base a (t + 1)

end leanXmss.Spec
