module

public import Proof.Spec.CountKeygen

@[expose] public section

/-!
# The calls of the signer

The signer under a well-formed secret key makes `signFixed = 314,587` calls of `π` plus one per
attempt of its search, whatever `π` answers: `R0`, the `V` secrets, the chain steps up to the digits
(which sum to `T`), and the path's `2^CACHED` one-time public keys and subtree. `signTries` is the
signer with the number of attempts of its search.
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model Calls

/-- `search`, with the number of digests it hashed. -/
def searchTries (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → Perm (Option (Bytes × List ℕ) × ℕ)
  | 0, _ => pure (none, 0)
  | attempts + 1, c => do
      let R := le N ((R0 + c) % 2 ^ (8 * N))
      let x := digits (← digest P e m R)
      if x.sum = T then pure (some (R, x), 1)
      else (fun r ↦ (r.1, r.2 + 1)) <$> searchTries P e m R0 attempts (c + 1)

/-- `sign`, with the number of attempts of its search. -/
def signTries (sk : SecretKey) (e : ℕ) (m : Bytes) : Perm (Option Bytes × ℕ) := do
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then pure (none, 0) else do
    let R0 ← ofLe <$> th sk.P (adrs RANDOMIZER 0 e) (sk.S ++ m)
    let r ← searchTries sk.P e m R0 ATTEMPTS 0
    match r with
    | (none, tries) => pure (none, tries)
    | (some (R, x), tries) => do
      let values ← (List.range V).mapM fun i ↦ do
        chain sk.P e i (← secret sk.P sk.S e i) 0 (x.getD i 0)
      let path ← path sk e
      pure (some (le 4 e ++ R ++ values.flatten ++ path.flatten), tries)

/-- The signer's calls of `π` outside its search: `R0`, the `V` secrets, the `T` chain steps up to
the digits, and the `2^CACHED` one-time public keys and the `2^CACHED − 1` nodes of the path. -/
def signFixed : ℕ := 1 + V + T + (2 ^ CACHED * 306 + (2 ^ CACHED - 1))

theorem signFixed_eq : signFixed = 314_587 := by decide

/-- The most calls of `π` of one signature: the search to its limit. -/
def signCalls : ℕ := signFixed + ATTEMPTS

theorem signCalls_eq : signCalls = 4_295_281_883 := by decide

theorem searchTries_fst (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) : ∀ attempts c,
    Prod.fst <$> searchTries P e m R0 attempts c = search P e m R0 attempts c
  | 0, _ => by simp [searchTries, search]
  | attempts + 1, c => by
    rw [searchTries, search, map_bind]
    refine bind_congr fun d ↦ ?_
    dsimp only
    split
    · simp
    · rw [Functor.map_map]
      exact searchTries_fst P e m R0 attempts (c + 1)

/-- Forgetting the attempts gives the signer back. -/
theorem signTries_fst (sk : SecretKey) (e : ℕ) (m : Bytes) :
    Prod.fst <$> signTries sk e m = sign sk e m := by
  rw [signTries, sign]
  split
  · simp
  · rw [map_bind]
    refine bind_congr fun R0 ↦ ?_
    rw [← searchTries_fst, bind_map_left, map_bind]
    refine bind_congr fun r ↦ ?_
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · simp
    · simp only [map_bind, map_pure]

namespace Calls

/-- The search: one call per attempt, and a found randomizer's digits have `V` digits of sum `T`. -/
theorem runs_searchTries {P m : Bytes} (e : ℕ) (R0 : ℕ) (hP : P.length ≤ PAD)
    (hm : m.length = MSG_LEN) : ∀ attempts c,
    Runs (searchTries P e m R0 attempts c) fun r n ↦ n = r.2 ∧ r.2 ≤ attempts ∧
      ∀ R x, r.1 = some (R, x) → x.sum = T ∧ x.length = V
  | 0, _ => Runs.pure _ ⟨rfl, le_rfl, fun _ _ h ↦ by cases h⟩
  | attempts + 1, c => by
    rw [searchTries]
    refine (runs_digest e hP hm (by rw [le_length]; exact N_le_PAD)).bind fun d n hn ↦ ?_
    dsimp only
    split
    · next hsum =>
      exact Runs.pure _ ⟨by rw [hn], by omega, fun R x h ↦ by
        cases h
        exact ⟨hsum, digits_length d⟩⟩
    · exact Runs.map ((runs_searchTries e R0 hP hm attempts (c + 1)).mono fun r k hk ↦
        ⟨by rw [hn, hk.1]; omega, by dsimp only; omega, hk.2.2⟩)

/-- The path: the `2^CACHED` one-time public keys and the `2^CACHED − 1` nodes of the subtree. -/
theorem runs_path (sk : SecretKey) (hsk : sk.WellFormed) (e : ℕ) :
    Runs (path sk e) fun _ n ↦ n = 314_367 := by
  have hP : sk.P.length ≤ PAD := hsk.P ▸ N_le_PAD
  unfold path
  dsimp only
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 306) _ fun j _ ↦
    runs_wotsPk _ hP hsk.S).bind fun leaves m hl ↦
      (runs_merkle _ hP CACHED leaves fun v hv ↦ (Forall₂.mem hl.1 v hv).le).bind fun _ k hk ↦
        Runs.pure _ ?_
  rw [hl.2, hk.2.2, ← hl.1.length_eq, sum_map_const, List.length_range]
  decide +kernel

/-- The values of a codeword: `V` secrets and the steps up to the digits. -/
theorem sum_range_getD (x : List ℕ) (hx : x.length = V) :
    ((List.range V).map fun i ↦ 1 + x.getD i 0).sum = V + x.sum := by
  rw [List.sum_map_add, sum_map_const, List.length_range, Nat.mul_one, ← hx, map_range_getD]

/-- The signer under a well-formed secret key: at most `signFixed` calls plus one per attempt,
exactly that many when it signs, and at most `ATTEMPTS` attempts. -/
theorem runs_signTries (sk : SecretKey) (hsk : sk.WellFormed) (e : ℕ) (m : Bytes) :
    Runs (signTries sk e m) fun r n ↦ r.2 ≤ ATTEMPTS ∧ n ≤ signFixed + r.2 ∧
      (r.1.isSome → n = signFixed + r.2) := by
  have hP : sk.P.length ≤ PAD := hsk.P ▸ N_le_PAD
  unfold signTries
  split
  · exact Runs.pure _ ⟨Nat.zero_le _, Nat.zero_le _, fun h ↦ by cases h⟩
  · next hv =>
    have hm : m.length = MSG_LEN := by
      by_contra h
      exact hv (Or.inl h)
    refine (Runs.map (f := ofLe) (Q := fun _ n ↦ n = 1)
      ((runs_th_input _ hP (adrs_length _ _ _ _)).mono fun _ _ h ↦ by
        rw [h.2, List.length_append, hsk.S, hm]
        rfl)).bind fun R0 n hn ↦
      (runs_searchTries e R0 hP hm ATTEMPTS 0).bind fun r k hr ↦ ?_
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · refine Runs.pure _ ⟨hr.2.1, ?_, fun h ↦ by cases h⟩
      dsimp only at hr ⊢
      rw [hn, hr.1, signFixed_eq]
      clear hr
      omega
    · obtain ⟨hsum, hlen⟩ := hr.2.2 R x rfl
      dsimp only at hr ⊢
      refine (Runs.mapM (Q := fun _ _ ↦ True) (fun i ↦ 1 + x.getD i 0) _ fun i _ ↦
        (runs_secret e i hP hsk.S).bind fun s _ hs ↦
          (runs_chain e i 0 _ hP hs.1).mono fun _ _ h ↦ ⟨trivial, by rw [hs.2, h.2]; rfl⟩).bind
        fun _ v hvalues ↦ (runs_path sk hsk e).bind fun _ p hp ↦
          Runs.pure _ ⟨hr.2.1, ?_, fun _ ↦ ?_⟩ <;>
      · rw [hn, hr.1, hvalues.2, sum_range_getD x hlen, hsum, hp, signFixed_eq,
          show V = 72 from rfl, show T = 147 from rfl]
        clear hr
        omega

end Calls

end leanXmss.Spec
