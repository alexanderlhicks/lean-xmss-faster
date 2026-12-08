module

public import Proof.Correctness.Cells
public import Proof.Signing.Transfer

@[expose] public section

set_option linter.constructorNameAsVariable false

/-!
# A failed signature with the random oracle

The signer fails when its search rejects all its `2^32` attempts: it leaves every attempt's input
cached with a rejected answer (`search_none_cached`). The `2^32` randomizers `R0 + c` contain a
block of `2^31` randomizers `hi · 2^31 + j`, so a failed signature fills a cell of `2^31` digest
inputs (`cellPoint`), whatever the adversary queried before. The cells' potential then bounds the
failure: after `n` hash queries in all, a cell is full with probability at most `n · δ`, when
`rho ^ 2^31 ≤ δ` (`romBoundAdv_failScheme`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Correctness

open Model Transfer Transfer.SufCma Spec Spec.Gen Calls

/-! ### The cells of the digest inputs -/

/-- A cell: a parameter, a leaf index, a message and the high part of a randomizer. -/
abbrev Cell := Bytes × ℕ × Bytes × ℕ

/-- Point `j` of a cell: the digest input of the randomizer `hi · 2^31 + j`. -/
def cellPoint (k : Cell) (j : ℕ) : Bytes :=
  pad k.1 ++ adrs MESSAGE 0 k.2.1 ++ (k.2.2.1 ++ pad (le N (k.2.2.2 * 2 ^ 31 + j)))

/-- A cell has `2^31` points, when its parameter, leaf index, message and high part are a signer's. -/
def cellSize (k : Cell) : ℕ :=
  if k.1.length = N ∧ k.2.1 < 2 ^ 32 ∧ k.2.2.1.length = MSG_LEN ∧ k.2.2.2 < 2 ^ 113 then 2 ^ 31
  else 0

/-- A rejected answer weighs one, an accepted one nothing, an uncached point `rho`. -/
noncomputable def cellGain (_ : Cell) : Option (BitVec 256) → ℝ≥0∞
  | some u => if Codeword u then 0 else 1
  | none => rho

theorem of_lt_cellSize {k : Cell} {j : ℕ} (hj : j < cellSize k) :
    (k.1.length = N ∧ k.2.1 < 2 ^ 32 ∧ k.2.2.1.length = MSG_LEN ∧ k.2.2.2 < 2 ^ 113) ∧ j < 2 ^ 31 := by
  unfold cellSize at hj
  split_ifs at hj with h
  · exact ⟨h, hj⟩
  · exact absurd hj (Nat.not_lt_zero _)

theorem adrs_message (e : ℕ) :
    adrs MESSAGE 0 e = le 4 e ++ (le 3 0 ++ le 1 (MESSAGE + 32 * 0) ++ List.replicate 8 0) := by
  simp only [adrs, List.append_assoc]

theorem cellPoint_inj (k k' : Cell) (j j' : ℕ) (hj : j < cellSize k) (hj' : j' < cellSize k')
    (h : cellPoint k j = cellPoint k' j') : k = k' ∧ j = j' := by
  obtain ⟨⟨hP, he, hm, hhi⟩, hj⟩ := of_lt_cellSize hj
  obtain ⟨⟨hP', he', hm', hhi'⟩, hj'⟩ := of_lt_cellSize hj'
  obtain ⟨P, e, m, hi⟩ := k
  obtain ⟨P', e', m', hi'⟩ := k'
  dsimp only at *
  unfold cellPoint at h
  dsimp only at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by
    rw [pad_length (hP ▸ N_le_PAD), pad_length (hP' ▸ N_le_PAD)])
  obtain ⟨ha, h5⟩ := List.append_inj h2 (by rw [adrs_length, adrs_length])
  rw [adrs_message, adrs_message] at ha
  have h3 := (List.append_inj ha (by rw [le_length, le_length])).1
  obtain ⟨h6, h7⟩ := List.append_inj h5 (by rw [hm, hm'])
  have hPP := pad_inj hP hP' h1
  have hee := le_inj (w := 4) (by norm_num; omega) (by norm_num; omega) h3
  have hRR := le_inj (w := N) (by norm_num [N]; omega) (by norm_num [N]; omega)
    (pad_inj (le_length _ _) (le_length _ _) h7)
  subst hPP hee h6
  have hhi : hi = hi' := by omega
  subst hhi
  exact ⟨rfl, by omega⟩

theorem cellGain_mean (k : Cell) :
    ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] * cellGain k (some u) ≤
      cellGain k none := by
  have h := tsum_uniform_ite 1
  simp only [mul_one] at h
  simp only [cellGain]
  rw [h]

/-- A cell of the cache is full. -/
def HasFullCell (c : Cache) : Prop := ∃ k, Full cellPoint cellSize cellGain c k

/-! ### A failed search -/

theorem roRun_le {α : Type} {X : OracleComp SchemeHashSpec α} {c : Cache} {o : α × Cache}
    (ho : o ∈ support (roRun X c)) : c ≤ o.2 := by
  rw [← run_romImpl_liftM] at ho
  exact le_of_mem_support_run _ c ho

/-- A failed search leaves every one of its inputs cached with a rejected answer. -/
theorem search_none_cached (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ (a c₀ : ℕ) (σ : Cache), ∀ o ∈ support (roRun (searchTries khH P e m R0 a c₀) σ),
      o.1.1 = none → ∀ j < a, ∃ u, o.2 (dIn P e m R0 (c₀ + j)) = some u ∧ ¬ Codeword u := by
  intro a
  induction a with
  | zero => intro _ _ _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ a ih =>
    intro c₀ σ o ho hnone j hj
    rw [Gen.searchTries, digest_khH, bind_map_left, roRun_bind, roRun_khH, mem_support_bind_iff] at ho
    obtain ⟨w, hw, ho⟩ := ho
    rw [support_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hcached := (roStep_support _ σ hz).2.1
    dsimp only at ho
    by_cases hcw : Codeword z.1
    · have hc : (digits ((digestBytesEquivBitVec.symm z.1).toList.take N)).sum = T := hcw
      simp only [hc, ite_true, roRun_pure, support_pure, Set.mem_singleton_iff] at ho
      subst ho
      cases hnone
    · have hc : ¬ (digits ((digestBytesEquivBitVec.symm z.1).toList.take N)).sum = T := hcw
      simp only [hc, ite_false, roRun_map, support_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      rcases j with _ | j
      · exact ⟨z.1, roRun_le ho' hcached, hcw⟩
      · have := ih (c₀ + 1) z.2 o' ho' hnone j (by omega)
        rwa [show c₀ + 1 + j = c₀ + (j + 1) by omega] at this

/-- The block of `2^31` randomizers above `R0`'s: `R0 + c` for an attempt `c < 2^32`. -/
theorem exists_attempt (R0 j : ℕ) (hj : j < 2 ^ 31) :
    ∃ c < 2 ^ 32, (R0 + c) % 2 ^ (8 * N) = ((R0 / 2 ^ 31 + 1) % 2 ^ 113) * 2 ^ 31 + j := by
  refine ⟨2 ^ 31 - R0 % 2 ^ 31 + j, by omega, ?_⟩
  norm_num [N] at hj ⊢
  omega

/-! ### A failed signature -/

theorem length_of_mem_support_khH {d v : Bytes} (h : v ∈ support (khH d)) : v.length = 32 := by
  rw [khH, support_map] at h
  obtain ⟨u, -, rfl⟩ := h
  simp

theorem P_length_eq_of_mem_support_keygenWith {n h c : ℕ} {seed : Bytes} {keys : Bytes × SecretKey}
    (hk : keys ∈ support (keygenWith khH n h c seed)) : keys.2.P.length = N := by
  unfold keygenWith at hk
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hk
  obtain ⟨S, -, P, hP, -, -, -, -, rfl⟩ := hk
  rw [Gen.parameter, Gen.th, support_map] at hP
  obtain ⟨w, hw, rfl⟩ := hP
  rw [List.length_take, length_of_mem_support_khH hw]
  rfl

/-- Key generation from a seed and one signature: whether the signer returns nothing. -/
noncomputable def signFails (f : Vector UInt8 32 × Fin (2 ^ H) × Vector UInt8 MSG_LEN) :
    OracleComp SchemeHashSpec Bool :=
  (fun r ↦ r.1.isNone) <$> (keygen khH f.1.toList >>= fun keys ↦ signTries khH keys.2 f.2.1 f.2.2.toList)

/-- **A failed signature fills a cell**, whatever the cache it starts from. -/
theorem full_of_signFails (f : Vector UInt8 32 × Fin (2 ^ H) × Vector UInt8 MSG_LEN) (c : Cache) :
    ∀ o ∈ support (roRun (signFails f) c), o.1 = true → HasFullCell o.2 := by
  intro o ho hfail
  rw [signFails, roRun_map, support_map] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  rw [roRun_bind, mem_support_bind_iff] at ho
  obtain ⟨z, hz, ho⟩ := ho
  have hP : z.1.2.P.length = N := P_length_eq_of_mem_support_keygenWith (mem_support_of_roRun hz)
  have hnone : o.1.1 = none := by simpa using hfail
  obtain ⟨seed, e, m⟩ := f
  dsimp only at ho hnone ⊢
  have he : (e : ℕ) < 2 ^ H := e.isLt
  have hm : m.toList.length = MSG_LEN := by simp
  rw [Gen.signTries, Gen.signTriesWith, ite_eq_right (by rw [hm]; simp), roRun_bind,
    mem_support_bind_iff] at ho
  obtain ⟨y, -, ho⟩ := ho
  rw [roRun_bind, mem_support_bind_iff] at ho
  obtain ⟨s, hs, ho⟩ := ho
  rcases hs1 : s.1 with ⟨_ | ⟨R, x⟩, tries⟩
  · rw [hs1] at ho
    dsimp only at ho
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    have hall := search_none_cached _ _ _ _ ATTEMPTS 0 y.2 s hs (by rw [hs1])
    have hhi : (y.1 / 2 ^ 31 + 1) % 2 ^ 113 < 2 ^ 113 := Nat.mod_lt _ (by positivity)
    refine ⟨(z.1.2.P, e, m.toList, (y.1 / 2 ^ 31 + 1) % 2 ^ 113), ?_, fun j hj ↦ ?_⟩
    · unfold cellSize
      rw [ite_eq_left ⟨hP, he.trans_eq (by norm_num [H]), hm, hhi⟩]
      positivity
    obtain ⟨-, hj⟩ := of_lt_cellSize hj
    obtain ⟨t, ht, hEq⟩ := exists_attempt y.1 j hj
    obtain ⟨u, hu, hcw⟩ := hall t (ht.trans_eq (by norm_num [ATTEMPTS]))
    have hpt : cellPoint (z.1.2.P, e, m.toList, (y.1 / 2 ^ 31 + 1) % 2 ^ 113) j =
        dIn z.1.2.P e m.toList y.1 (0 + t) := by
      rw [cellPoint, dIn, Nat.zero_add, hEq]
    rw [hpt, hu]
    refine ⟨Option.some_ne_none u, ?_⟩
    simp [cellGain, hcw]
  · rw [hs1] at ho
    dsimp only at ho
    simp only [roRun_bind, mem_support_bind_iff, roRun_pure, support_pure,
      Set.mem_singleton_iff] at ho
    obtain ⟨_, -, _, -, rfl⟩ := ho
    cases hnone

/-! ### The scheme of a failure -/

/-- A scheme whose forgery is a seed, a leaf index and a message: its verifier runs key generation
from the seed and one signature of the message at the leaf index, and accepts when the signer returns
nothing. -/
noncomputable def failScheme :
    SchemeWithHash Unit Unit Unit Unit Unit (Vector UInt8 32 × Fin (2 ^ H) × Vector UInt8 MSG_LEN) where
  sample := pure ()
  keygen _ := pure ((), ())
  sign _ _ := pure ()
  verify _ f := signFails f
  win _ _ := true

/-! ### Hash calls from permutation calls -/

/-- Each hash call makes at least one call of `π`. -/
theorem hashCalls_le {α : Type} :
    ∀ (X : OracleComp SchemeHashSpec α) {Q : ℕ},
      QueryCostAtMost (simulateQ schemeHashOverPermutation X) permutationCallCost Q →
      QueryCostAtMost X (fun _ ↦ 1) Q := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind t k ih =>
    intro Q h
    rw [simulateQ_query_bind] at h
    change QueryCostAtMost ((digestBytesEquivBitVec <$> keccak256OverPermutation t) >>= fun u ↦
      simulateQ schemeHashOverPermutation (k u)) permutationCallCost Q at h
    rw [bind_map_left] at h
    obtain ⟨h1, h2⟩ := isWeightBound_keccakK_bind_inv t h
    rw [isWeightBound_query_bind_iff]
    refine ⟨by omega, fun u ↦ ?_⟩
    have := h2 (digestBytesEquivBitVec.symm u)
    rw [Equiv.apply_symm_apply] at this
    exact (ih u this).mono (by omega)

theorem liftM_hashW {α : Type} :
    ∀ (X : OracleComp SchemeHashSpec α) {Q : ℕ}, QueryCostAtMost X (fun _ ↦ 1) Q →
      QueryCostAtMost (liftM X : OracleComp World α) hashW Q := by
  intro X
  change ∀ {Q : ℕ}, _ → QueryCostAtMost (OracleComp.liftComp X World) hashW Q
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind t k ih =>
    intro Q h
    rw [isWeightBound_query_bind_iff] at h
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change QueryCostAtMost (liftM (World.query (.inr t)) >>= fun u ↦
      OracleComp.liftComp (k u) World) hashW Q
    exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- The calls of `π` of key generation and one signature. -/
def Vc : ℕ := keygenCalls + signCalls

theorem signFails_cost (f : Vector UInt8 32 × Fin (2 ^ H) × Vector UInt8 MSG_LEN) :
    QueryCostAtMost (simulateQ schemeHashOverPermutation (signFails f)) permutationCallCost Vc := by
  rw [signFails, simulateQ_map, simulateQ_bind, simulate_keygen]
  simp only [simulate_signTries]
  exact isWeightBound_map _ (queryCostAtMost_of_runs _ (runs_keygenSign _ (by simp) _ _))

/-- The game of `failScheme` with the random oracle: the adversary's hash calls and those of key
generation and one signature. -/
theorem romGame_failScheme_cost
    (main : Unit → OracleComp (World + (Unit →ₒ Unit)) (Vector UInt8 32 × Fin (2 ^ H) × Vector UInt8 MSG_LEN))
    (q : ℕ) (hq : QueryCostAtMost (main ()) advHashCalls q) :
    QueryCostAtMost (romGame failScheme main) hashW (q + Vc) := by
  unfold romGame
  have h0 := isWeightBound_liftM_probComp hashW (fun _ ↦ rfl) failScheme.sample
  refine (h0.bind fun _ ↦ ?_).mono (Nat.zero_add _).le
  change QueryCostAtMost (liftM (pure ((), ()) : OracleComp SchemeHashSpec (Unit × Unit)) >>= _) _ _
  refine ((liftM_hashW _ (isWeightBound_pure _ _ 0)).bind fun _ ↦ ?_).mono (Nat.zero_add _).le
  have hphase := isWeightBound_run_simulateQ_writer
    (QueryImpl.ofLift World (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp World)) +
      signingOracle failScheme ()) advHashCalls hashW (fun t ↦ by
        rcases t with t | r
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog (Unit →ₒ Unit)))) <$>
            (liftM (World.query t) : OracleComp World _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
            rcases t with n | x <;> simp [advHashCalls, hashW]))
        · simp only [signingOracle, QueryImpl.add_apply_inr, QueryImpl.withLogging_apply,
            WriterT.run_bind', WriterT.run_monadLift']
          refine (isWeightBound_map _ (liftM_hashW _ (isWeightBound_pure _ _ 0))).bind
            (b := 0) fun x ↦ isWeightBound_map _ ?_
          simp only [WriterT.run_tell, pure_bind, WriterT.run_pure]
          exact isWeightBound_map _ (isWeightBound_pure _ _ 0)) hq
  exact hphase.bind fun z ↦ ((liftM_hashW _ (hashCalls_le _ (signFails_cost z.1))).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by omega)

/-- **The failure with the random oracle**: an adversary that makes `q` hash calls itself wins the
game of `failScheme` with probability at most `(q + Vc) · δ`. -/
theorem romBoundAdv_failScheme (δ : ℝ≥0∞) (hδ : rho ^ 2 ^ 31 ≤ δ) :
    RomBoundAdv failScheme (fun q ↦ ((q + Vc : ℕ) : ℝ≥0∞) * δ) 0 := by
  intro q main hq _
  rw [prob_romExperiment, StateT.run'_eq, prEvent_map]
  show _ ≤ ((q + Vc : ℕ) : ℝ≥0∞) * δ
  have hfull := prEvent_full_le cellPoint cellSize cellGain δ cellPoint_inj cellGain_mean
    (fun k hk ↦ ?_) _ _ (romGame_failScheme_cost main q (hq ()))
  refine le_trans (prEvent_mono_of_support _ _ _ fun o ho hwin ↦ ?_) hfull
  · unfold romGame at ho
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨_, -, _, -, w, -, v, hv, rfl⟩ := ho
    rw [run_romImpl_liftM] at hv
    exact full_of_signFails _ _ v hv (by simpa [failScheme] using hwin)
  · obtain ⟨⟨-, -, -, -⟩, -⟩ := of_lt_cellSize (j := 0) hk
    have hsize : cellSize k = 2 ^ 31 := by
      unfold cellSize
      rw [ite_eq_left (of_lt_cellSize (j := 0) hk).1]
    rw [hsize]
    exact hδ

end leanXmss.Correctness
