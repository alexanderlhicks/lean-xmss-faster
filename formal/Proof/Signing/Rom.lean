module

public import Proof.Signing.Generic
public import Proof.Transfer.AdvBudget

@[expose] public section

/-!
# The signer's search with a random oracle

The scheme with Keccak-256 a query of the hash oracle (`khH`): over `π` it is the specification
(`simulate_keygen`, `simulate_signTries`, `simulate_verify`). With the lazily sampled random oracle
(`roRun`):

* key generation and the randomizer `R0` hash no digest input, an input of 112 bytes whose byte 39
  (the address type) is `MESSAGE` (`IsDigestInput`): their inputs have other lengths or other
  address types (`allQ_keygenWith`, `allQ_th`);
* so when the search starts, none of its inputs is cached: they are digest inputs, distinct for
  distinct attempts (`dIn_inj`), and each attempt draws a fresh answer, which the search rejects
  with probability `rho` (`search_rom`): it makes more than `n` attempts with probability at most
  `rho ^ n`;
* key generation then one signature is slow or fails with probability at most `rho ^ X`
  (`keygenSign_rom`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Spec.Gen

open Model Transfer Transfer.SufCma Calls

/-! ### Keccak-256 as a query -/

/-- Keccak-256 as a query of the hash oracle: the 32 bytes of its answer. -/
noncomputable def khH (d : Bytes) : OracleComp SchemeHashSpec Bytes :=
  (fun b ↦ (digestBytesEquivBitVec.symm b).toList) <$>
    (liftM (SchemeHashSpec.query d) : OracleComp SchemeHashSpec (BitVec 256))

theorem simulate_khH (d : Bytes) :
    simulateQ schemeHashOverPermutation (khH d) = keccak256 d := by
  simp only [khH, simulateQ_map, simulateQ_spec_query, schemeHashOverPermutation,
    keccak256OverPermutation, Functor.map_map, Equiv.symm_apply_apply, Spec.keccak256]
  rfl

theorem simulate_kh : (fun d ↦ simulateQ schemeHashOverPermutation (khH d)) = keccak256 :=
  funext simulate_khH

theorem simulate_keygen (seed : Bytes) :
    simulateQ schemeHashOverPermutation (keygen khH seed) = Spec.keygen seed := by
  rw [keygen_eq, ← simulate_kh]
  exact (simulateMap schemeHashOverPermutation).keygen khH seed

theorem simulate_signTries (sk : SecretKey) (e : ℕ) (m : Bytes) :
    simulateQ schemeHashOverPermutation (signTries khH sk e m) = Spec.signTries sk e m := by
  rw [signTries_eq, ← simulate_kh]
  exact (simulateMap schemeHashOverPermutation).signTries khH sk e m

theorem simulate_verify (pk m sig : Bytes) :
    simulateQ schemeHashOverPermutation (verify khH pk m sig) = Spec.verify pk m sig := by
  rw [verify_eq, ← simulate_kh]
  exact (simulateMap schemeHashOverPermutation).verify khH pk m sig

/-! ### Runs with the random oracle -/

abbrev Cache := SchemeHashSpec.QueryCache

/-- The hash oracle answered by the lazily sampled random oracle. -/
noncomputable def roImpl : QueryImpl SchemeHashSpec (StateT Cache ProbComp) :=
  fun t ↦ SchemeHashSpec.romImpl (.inr t)

/-- A computation over the hash run with the lazily sampled random oracle, from a cache. -/
noncomputable def roRun {α : Type} (X : OracleComp SchemeHashSpec α) (c : Cache) :
    ProbComp (α × Cache) :=
  (simulateQ roImpl X).run c

section RoRun

variable {α β : Type}

theorem run_romImpl_liftM (X : OracleComp SchemeHashSpec α) (c : Cache) :
    (simulateQ SchemeHashSpec.romImpl (liftM X : OracleComp World α)).run c = roRun X c := by
  rw [show (liftM X : OracleComp World α) = OracleComp.liftComp X World from rfl,
    QueryImpl.simulateQ_liftComp_right_eq_of_apply _ roImpl (fun _ ↦ rfl)]
  rfl

theorem roRun_pure (a : α) (c : Cache) : roRun (pure a : OracleComp SchemeHashSpec α) c = pure (a, c) := by
  simp [roRun]

theorem roRun_bind (X : OracleComp SchemeHashSpec α) (f : α → OracleComp SchemeHashSpec β) (c : Cache) :
    roRun (X >>= f) c = roRun X c >>= fun o ↦ roRun (f o.1) o.2 := by
  simp only [roRun, simulateQ_bind, StateT.run_bind]

theorem roRun_map (f : α → β) (X : OracleComp SchemeHashSpec α) (c : Cache) :
    roRun (f <$> X) c = (fun o ↦ (f o.1, o.2)) <$> roRun X c := by
  simp only [roRun, simulateQ_map, StateT.run_map]

theorem roRun_query (d : Bytes) (c : Cache) :
    roRun (liftM (SchemeHashSpec.query d) : OracleComp SchemeHashSpec (BitVec 256)) c =
      roStep d c := by
  rw [roRun, simulateQ_spec_query]
  exact romImpl_inr_run d c

theorem roRun_khH (d : Bytes) (c : Cache) :
    roRun (khH d) c = (fun z ↦ ((digestBytesEquivBitVec.symm z.1).toList, z.2)) <$> roStep d c := by
  rw [khH, roRun_map, roRun_query]

theorem mem_support_of_roRun {X : OracleComp SchemeHashSpec α} {c : Cache} {o : α × Cache}
    (h : o ∈ support (roRun X c)) : o.1 ∈ support X :=
  mem_support_of_mem_support_simulateQ_run roImpl X c h

end RoRun

/-! ### Digest inputs -/

/-- A digest input: 112 bytes, of address type `MESSAGE`. -/
def IsDigestInput (x : Bytes) : Prop := x.length = 112 ∧ x[39]? = some 12

/-- A cache without a digest input. -/
def KeysIn (c : Cache) : Prop := ∀ x, c x ≠ none → ¬ IsDigestInput x

/-- Every input that a computation hashes is not a digest input. -/
abbrev NoDigest {α : Type} (X : OracleComp SchemeHashSpec α) : Prop :=
  AllQueriesSatisfy X fun x ↦ ¬ IsDigestInput x

section AllQ

variable {α β γ : Type} {Q : List UInt8 → Prop}

theorem allQ_bind_support {X : OracleComp SchemeHashSpec α} {f : α → OracleComp SchemeHashSpec β}
    (hX : AllQueriesSatisfy X Q) (hf : ∀ a ∈ support X, AllQueriesSatisfy (f a) Q) :
    AllQueriesSatisfy (X >>= f) Q := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a (by simp)
  | query_bind t k ih =>
    rw [bind_assoc, allQueriesSatisfy_query_bind_iff]
    rw [allQueriesSatisfy_query_bind_iff] at hX
    refine ⟨hX.1, fun u ↦ ih u (hX.2 u) fun a ha ↦ hf a ?_⟩
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, ha⟩

theorem allQ_map (g : α → β) {X : OracleComp SchemeHashSpec α} (hX : AllQueriesSatisfy X Q) :
    AllQueriesSatisfy (g <$> X) Q := by
  rw [← bind_pure_comp]
  exact allQueriesSatisfy_bind hX fun _ ↦ allQueriesSatisfy_pure _ _

theorem allQ_mapM {f : α → OracleComp SchemeHashSpec β} :
    ∀ l : List α, (∀ a ∈ l, AllQueriesSatisfy (f a) Q) → AllQueriesSatisfy (l.mapM f) Q
  | [], _ => by rw [List.mapM_nil]; exact allQueriesSatisfy_pure _ _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (h a List.mem_cons_self) fun _ ↦
      allQueriesSatisfy_bind (allQ_mapM l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) fun _ ↦
        allQueriesSatisfy_pure _ _

theorem allQ_foldlM {f : β → α → OracleComp SchemeHashSpec β} :
    ∀ (l : List α) (b : β), (∀ b, ∀ a ∈ l, AllQueriesSatisfy (f b a) Q) →
      AllQueriesSatisfy (l.foldlM f b) Q
  | [], _, _ => by rw [List.foldlM_nil]; exact allQueriesSatisfy_pure _ _
  | a :: l, b, h => by
    rw [List.foldlM_cons]
    exact allQueriesSatisfy_bind (h b a List.mem_cons_self) fun b' ↦
      allQ_foldlM l b' fun b'' c hc ↦ h b'' c (List.mem_cons_of_mem _ hc)

end AllQ

theorem toUInt8_ne {n : ℕ} (h : n % 256 ≠ 12) : n.toUInt8 ≠ 12 := by
  intro he
  have := congrArg UInt8.toNat he
  simp only [Nat.toUInt8, UInt8.toNat_ofNat] at this
  exact h (by simpa using this)

theorem adrs_get7 (typ hi lo step : ℕ) :
    (adrs typ hi lo step)[7]? = some (typ + 32 * step).toUInt8 := by
  simp [adrs, le, List.range_succ]

theorem pad_P_length {P : Bytes} (hP : P.length ≤ PAD) : (pad P).length = 32 := pad_length hP

theorem input_get39 {P : Bytes} (hP : P.length ≤ PAD) (A y : Bytes) (hA : A.length = 16) :
    (pad P ++ A ++ y)[39]? = A[7]? := by
  rw [List.append_assoc, List.getElem?_append_right (by rw [pad_P_length hP]; omega),
    pad_P_length hP, List.getElem?_append_left (by omega)]

theorem allQ_khH {d : Bytes} (hd : ¬ IsDigestInput d) : NoDigest (khH d) :=
  allQ_map _ ((allQueriesSatisfy_query_iff d _).mpr hd)

/-- The tweakable hash under a parameter of at most `PAD` bytes, at an address of another type than
`MESSAGE`. -/
theorem allQ_th {P : Bytes} (hP : P.length ≤ PAD) (typ hi lo step : ℕ)
    (htyp : (typ + 32 * step) % 256 ≠ 12) (y : Bytes) :
    NoDigest (th khH P (adrs typ hi lo step) y) := by
  refine allQ_map _ (allQ_khH fun h ↦ ?_)
  have h39 := h.2
  rw [input_get39 hP _ _ (adrs_length _ _ _ _), adrs_get7] at h39
  exact toUInt8_ne htyp (Option.some.inj h39)

section Blocks

variable {P : Bytes} (hP : P.length ≤ PAD)
include hP

theorem allQ_secret (S : Bytes) (e i : ℕ) : NoDigest (secret khH P S e i) :=
  allQ_th hP _ _ _ _ (by decide) _

theorem allQ_chain (e i : ℕ) (v : Bytes) (s t : ℕ) : NoDigest (chain khH P e i v s t) :=
  allQ_foldlM _ _ fun _ j _ ↦ allQ_th hP _ _ _ _ (by unfold CHAIN; omega) _

theorem allQ_wotsPk (S : Bytes) (e : ℕ) : NoDigest (wotsPk khH P S e) :=
  allQueriesSatisfy_bind (allQ_mapM _ fun i _ ↦ allQueriesSatisfy_bind (allQ_secret hP S e i)
    fun _ ↦ allQ_chain hP _ _ _ _ _) fun _ ↦ allQ_th hP _ _ _ _ (by decide) _

theorem allQ_merkle (first : ℕ) : ∀ h leaves, NoDigest (merkle khH P first h leaves)
  | 0, _ => allQueriesSatisfy_pure _ _
  | h + 1, leaves => by
    rw [merkle]
    exact allQueriesSatisfy_bind (allQ_merkle first h leaves) fun _ ↦
      allQueriesSatisfy_bind (allQ_mapM _ fun _ _ ↦ allQ_th hP _ _ _ _ (by decide) _) fun _ ↦
        allQueriesSatisfy_pure _ _

end Blocks

theorem length_of_mem_support_th {P A y v : Bytes} (h : v ∈ support (th khH P A y)) :
    v.length ≤ N := by
  rw [th, support_map] at h
  obtain ⟨w, -, rfl⟩ := h
  exact List.length_take_le _ _

/-- Key generation hashes no digest input. -/
theorem allQ_keygenWith (n h c : ℕ) {seed : Bytes} (hseed : seed.length = 32) :
    NoDigest (keygenWith khH n h c seed) := by
  unfold keygenWith
  refine allQueriesSatisfy_bind (allQ_khH fun hd ↦ ?_) fun S ↦ ?_
  · have := hd.1
    rw [List.length_append, TAG_length, hseed] at this
    omega
  refine allQ_bind_support (allQ_th (by simp [N, PAD]) _ _ _ _ (by decide) _) fun P hP ↦ ?_
  have hP' : P.length ≤ PAD := (length_of_mem_support_th hP).trans N_le_PAD
  exact allQueriesSatisfy_bind (allQ_mapM _ fun e _ ↦ allQ_wotsPk hP' S e) fun _ ↦
    allQueriesSatisfy_bind (allQ_merkle hP' 0 h _) fun _ ↦ allQueriesSatisfy_pure _ _

/-- The parameter of a key of key generation has at most `N` bytes. -/
theorem P_length_of_mem_support_keygenWith {n h c : ℕ} {seed : Bytes} {keys : Bytes × SecretKey}
    (hk : keys ∈ support (keygenWith khH n h c seed)) : keys.2.P.length ≤ N := by
  unfold keygenWith at hk
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hk
  obtain ⟨S, -, P, hP, -, -, -, -, rfl⟩ := hk
  exact length_of_mem_support_th hP

/-- A computation that hashes no digest input keeps a cache without one. -/
theorem keysIn_roRun {α : Type} {X : OracleComp SchemeHashSpec α} (hX : NoDigest X) :
    ∀ (c : Cache), KeysIn c → ∀ o ∈ support (roRun X c), KeysIn o.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro c hc o ho
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact hc
  | query_bind t k ih =>
    intro c hc o ho
    replace hX := (allQueriesSatisfy_query_bind_iff _ _ _).mp hX
    rw [roRun_bind, roRun_query, mem_support_bind_iff] at ho
    obtain ⟨z, hz, ho⟩ := ho
    refine ih z.1 (hX.2 z.1) z.2 ?_ o ho
    have hs := roStep_support t c hz
    intro x hx
    by_cases hxt : x = t
    · subst hxt
      exact hX.1
    · rw [hs.2.2 x hxt] at hx
      exact hc x hx

/-! ### The search's inputs -/

/-- The input of attempt `c` of the search from `R0`. -/
def dIn (P : Bytes) (e : ℕ) (m : Bytes) (R0 c : ℕ) : Bytes :=
  pad P ++ adrs MESSAGE 0 e ++ (m ++ pad (le N ((R0 + c) % 2 ^ (8 * N))))

theorem isDigestInput_dIn {P : Bytes} (hP : P.length ≤ PAD) (e : ℕ) {m : Bytes}
    (hm : m.length = MSG_LEN) (R0 c : ℕ) : IsDigestInput (dIn P e m R0 c) := by
  refine ⟨?_, ?_⟩
  · rw [dIn, List.length_append, List.length_append, List.length_append, pad_P_length hP,
      adrs_length, hm, pad_length (by rw [le_length]; exact N_le_PAD)]
    rfl
  · rw [dIn, input_get39 hP _ _ (adrs_length _ _ _ _), adrs_get7]
    rfl

theorem le_inj {w x y : ℕ} (hx : x < 2 ^ (8 * w)) (hy : y < 2 ^ (8 * w)) (h : le w x = le w y) :
    x = y := by
  have h' := congrArg ofLe h
  rw [ofLe_le, ofLe_le, show (256 : ℕ) ^ w = 2 ^ (8 * w) by rw [pow_mul]; norm_num,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
  exact h'

theorem pad_inj {R R' : Bytes} (hR : R.length = N) (hR' : R'.length = N) (h : pad R = pad R') :
    R = R' := by
  unfold pad at h
  rw [hR, hR'] at h
  exact List.append_inj_left' h rfl

/-- Distinct attempts hash distinct inputs. -/
theorem dIn_inj (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) {c c' : ℕ} (hc : c < 2 ^ (8 * N))
    (hc' : c' < 2 ^ (8 * N)) (h : dIn P e m R0 c = dIn P e m R0 c') : c = c' := by
  unfold dIn at h
  have h1 := List.append_cancel_left (List.append_cancel_left h)
  have h2 := le_inj (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    (pad_inj (le_length _ _) (le_length _ _) h1)
  have h3 : c ≡ c' [MOD 2 ^ (8 * N)] := Nat.ModEq.add_left_cancel' R0 h2
  exact Nat.ModEq.eq_of_lt_of_lt h3 hc hc'

/-! ### The search -/

/-- A codeword answer: the digits of its first `N` bytes sum to `T`. -/
def Codeword (u : BitVec 256) : Prop :=
  (digits ((digestBytesEquivBitVec.symm u).toList.take N)).sum = T

instance (u : BitVec 256) : Decidable (Codeword u) := inferInstanceAs (Decidable (_ = _))

/-- The share of answers that the search rejects. -/
noncomputable def rho : ℝ≥0∞ := Pr{let u ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[¬ Codeword u]

theorem tsum_uniform_ite (B : ℝ≥0∞) :
    ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
      (if Codeword u then 0 else B) = rho * B := by
  classical
  rw [rho, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u ↦ ?_
  by_cases h : Codeword u <;>
    simp only [h, ite_true, ite_false, not_true_eq_false, not_false_eq_true, mul_zero, zero_mul]

theorem digest_khH (P : Bytes) (e : ℕ) (m : Bytes) (R0 c : ℕ) :
    digest khH P e m (le N ((R0 + c) % 2 ^ (8 * N))) = (·.take N) <$> khH (dIn P e m R0 c) := rfl

/-- **The search over fresh inputs**: from a cache that holds none of the inputs of its attempts, it
makes more than `n` attempts, or fails, with probability at most `rho ^ n`. -/
theorem search_rom (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ (a c₀ : ℕ) (σ : Cache) (n : ℕ), n ≤ a → c₀ + a ≤ 2 ^ (8 * N) →
      (∀ j, c₀ ≤ j → j < c₀ + a → σ (dIn P e m R0 j) = none) →
      Pr{let o ← roRun (searchTries khH P e m R0 a c₀) σ}[o.1.1 = none ∨ n < o.1.2] ≤ rho ^ n
  | 0, c₀, σ, n, hn, _, _ => by
    obtain rfl : n = 0 := by omega
    rw [pow_zero]
    exact prEvent_le_one _
  | a + 1, c₀, σ, 0, _, _, _ => by
    rw [pow_zero]
    exact prEvent_le_one _
  | a + 1, c₀, σ, n + 1, hn, ha, hfresh => by
    have hσ : σ (dIn P e m R0 c₀) = none := hfresh c₀ le_rfl (by omega)
    rw [searchTries, digest_khH, bind_map_left, roRun_bind, roRun_khH, roStep_of_none hσ,
      bind_map_left, bind_assoc]
    simp only [pure_bind]
    rw [prEvent_bind_eq_tsum, pow_succ', ← tsum_uniform_ite]
    refine tsum_le_tsum fun u ↦ mul_le_mul' le_rfl ?_
    by_cases hcw : Codeword u
    · have hc : (digits ((digestBytesEquivBitVec.symm u).toList.take N)).sum = T := hcw
      simp only [hc, hcw, ite_true, roRun_pure]
      simp
    · have hc : ¬ (digits ((digestBytesEquivBitVec.symm u).toList.take N)).sum = T := hcw
      simp only [hc, hcw, ite_false]
      have hfresh' : ∀ j, c₀ + 1 ≤ j → j < c₀ + 1 + a →
          (σ.cacheQuery (dIn P e m R0 c₀) u) (dIn P e m R0 j) = none := by
        intro j hj hj'
        have hne : dIn P e m R0 j ≠ dIn P e m R0 c₀ := fun h ↦ by
          have := dIn_inj P e m R0 (by omega) (by omega) h
          omega
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hfresh j (by omega) (by omega)
      have ih := search_rom P e m R0 a (c₀ + 1) (σ.cacheQuery (dIn P e m R0 c₀) u) n (by omega)
        (by omega) hfresh'
      rw [roRun_map, prEvent_map]
      refine (prEvent_mono_of_support _ _ _ fun o _ h ↦ ?_).trans ih
      simp only at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

/-! ### The signer -/

/-- The signer's steps after its search keep its result: none, or a signature, and the attempts. -/
theorem signTriesWith_rom (sk : SecretKey) (hP : sk.P.length ≤ PAD) {A c h B e : ℕ} (he : e < B)
    {m : Bytes} (hm : m.length = MSG_LEN) (hA : A ≤ 2 ^ (8 * N)) {X : ℕ} (hX : X ≤ A) (σ : Cache)
    (hσ : KeysIn σ) :
    Pr{let o ← roRun (signTriesWith khH A c h B sk e m) σ}[o.1.1 = none ∨ X < o.1.2] ≤
      rho ^ X := by
  unfold signTriesWith
  rw [ite_eq_right (by rw [hm]; simp; omega), roRun_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
  have hz' : KeysIn z.2 := keysIn_roRun (allQ_map _ (allQ_th hP _ _ _ _ (by decide) _)) σ hσ z hz
  rw [roRun_bind]
  refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _
    (fun o ↦ o.1.1 = none ∨ X < o.1.2) _ fun o ho ↦ ?_).trans
    (search_rom sk.P e m z.1 A 0 z.2 X hX (by omega) fun j _ _ ↦ ?_)
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun o' ho' hev ↦ ho ?_
    have hmem := mem_support_of_roRun ho'
    rcases o with ⟨⟨_ | ⟨R, x⟩, tries⟩, s⟩
    · exact Or.inl rfl
    · dsimp only at hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨_, -, _, -, h⟩ := hmem
      rw [h] at hev
      simpa using hev
  · by_contra hne
    exact hz' _ hne (isDigestInput_dIn hP e hm z.1 j)

/-- **Key generation and one signature, with the random oracle**: the signer fails or makes more
than `X` attempts with probability at most `rho ^ X`. -/
theorem keygenSign_rom {seed : Bytes} (hseed : seed.length = 32) {e : ℕ} (he : e < 2 ^ H)
    {m : Bytes} (hm : m.length = MSG_LEN) {X : ℕ} (hX : X ≤ ATTEMPTS) :
    Pr{let o ← roRun (keygen khH seed >>= fun keys ↦ signTries khH keys.2 e m) ∅}[
      o.1.1 = none ∨ X < o.1.2] ≤ rho ^ X := by
  rw [roRun_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
  have hk : KeysIn z.2 := keysIn_roRun (allQ_keygenWith _ _ _ hseed) ∅ (fun x hx ↦ (hx rfl).elim) z hz
  have hP : z.1.2.P.length ≤ PAD :=
    (P_length_of_mem_support_keygenWith (mem_support_of_roRun hz)).trans N_le_PAD
  exact signTriesWith_rom z.1.2 hP he hm (by decide) hX z.2 hk

end leanXmss.Spec.Gen
