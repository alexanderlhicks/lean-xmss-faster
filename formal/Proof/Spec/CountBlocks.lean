module

public import Proof.Spec.Counted

@[expose] public section

/-!
# The calls of the building blocks

The calls of `π` of the building blocks of `Scheme/Spec.lean`, whatever `π` answers: the tweakable
hash (one call for an input of at most 87 bytes after the parameter and the address, 18 for a leaf),
a secret, a chain, a one-time public key, a digest, the levels of a tree and a climb.
-/

namespace leanXmss.Spec.Calls

open Model

/-- The tweakable hash under a parameter of at most `PAD` bytes and a 16-byte address. -/
theorem runs_th_input {P address : Bytes} (x : Bytes) (hP : P.length ≤ PAD)
    (ha : address.length = 16) :
    Runs (th P address x) fun h n ↦ h.length = N ∧ n = (48 + x.length) / 136 + 1 :=
  (runs_th P address x).mono fun _ _ h ↦ ⟨h.1, by
    rw [h.2, List.length_append, List.length_append, pad_length hP, ha]
    simp only [PAD]⟩

theorem N_le_PAD : N ≤ PAD := by decide

/-- A secret: one call. -/
theorem runs_secret {P S : Bytes} (e i : ℕ) (hP : P.length ≤ PAD) (hS : S.length = 32) :
    Runs (secret P S e i) fun v n ↦ v.length = N ∧ n = 1 :=
  (runs_th_input S hP (adrs_length _ _ _ _)).mono fun _ _ h ↦ ⟨h.1, by rw [h.2, hS]⟩

/-- A chain from `start` to `stop`: one call per step. -/
theorem runs_chain {P : Bytes} (e i : ℕ) {value : Bytes} (start stop : ℕ) (hP : P.length ≤ PAD)
    (hv : value.length = N) :
    Runs (chain P e i value start stop) fun v n ↦ v.length = N ∧ n = stop - start := by
  unfold chain
  refine (Runs.foldlM (fun v : Bytes ↦ v.length = N) 1 _ value (fun j _ v hv' ↦ ?_) hv).mono
    fun _ _ h ↦ ⟨h.1, by rw [h.2, List.length_range', Nat.mul_one]⟩
  refine (runs_th_input _ hP (adrs_length _ _ _ _)).mono fun _ _ h ↦ ⟨h.1, ?_⟩
  rw [h.2, List.length_append, pad_length (hv' ▸ N_le_PAD), le_length]
  rfl

/-- A one-time public key: `V` secrets, `V · (W − 1)` chain steps and the leaf, 18 calls for its
`48 + V · PAD` bytes; 306 calls. -/
theorem runs_wotsPk {P S : Bytes} (e : ℕ) (hP : P.length ≤ PAD) (hS : S.length = 32) :
    Runs (wotsPk P S e) fun v n ↦ v.length = N ∧ n = 306 := by
  unfold wotsPk
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 4) (List.range V) fun i _ ↦ ?_).bind
    fun ends n h ↦ ?_
  · exact (runs_secret e i hP hS).bind fun s _ hs ↦
      (runs_chain e i 0 (W - 1) hP hs.1).mono fun _ _ h ↦ ⟨h.1, by rw [hs.2, h.2]; rfl⟩
  · have hends : ∀ x ∈ ends, x.length ≤ PAD := fun x hx ↦ (Forall₂.mem h.1 x hx) ▸ N_le_PAD
    refine (runs_th_input _ hP (adrs_length _ _ _ _)).mono fun _ _ h' ↦ ⟨h'.1, ?_⟩
    rw [h'.2, h.2, flatMap_pad_length ends hends, ← h.1.length_eq]
    decide

/-- The digits of a digest: `V`, each below `W`. -/
theorem digits_length (d : Bytes) : (digits d).length = V := by simp [digits]

theorem digits_lt (d : Bytes) : ∀ a ∈ digits d, a < W := by
  intro a ha
  simp only [digits, List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact Nat.mod_lt _ (by decide)

/-- A digest: one call. -/
theorem runs_digest {P m R : Bytes} (e : ℕ) (hP : P.length ≤ PAD) (hm : m.length = MSG_LEN)
    (hR : R.length ≤ PAD) : Runs (digest P e m R) fun _ n ↦ n = 1 :=
  (runs_th_input _ hP (adrs_length _ _ _ _)).mono fun _ _ h ↦ by
    rw [h.2, List.length_append, hm, pad_length hR]
    rfl

/-! ### Trees -/

/-- The nodes of the levels `1` to `height` above `L` leaves. -/
def merkleCalls (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | height + 1 => merkleCalls L height + L / 2 ^ (height + 1)

theorem getLastD_mem_or {α : Type} (l : List α) (d : α) : l.getLastD d ∈ l ∨ l.getLastD d = d := by
  cases l with
  | nil => exact Or.inr rfl
  | cons a l =>
    left
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil a l),
      Option.getD_some]
    exact List.getLast_mem _

theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact Or.inl (List.getElem_mem h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
    exact Or.inr rfl

/-- A node: one call, for children of at most `PAD` bytes. -/
theorem runs_node {P left right : Bytes} (z j : ℕ) (hP : P.length ≤ PAD) (hl : left.length ≤ PAD)
    (hr : right.length ≤ PAD) : Runs (node P z j left right) fun v n ↦ v.length = N ∧ n = 1 :=
  (runs_th_input _ hP (adrs_length _ _ _ _)).mono fun _ _ h ↦ ⟨h.1, by
    rw [h.2, List.length_append, pad_length hl, pad_length hr]
    rfl⟩

/-- The levels `0` to `height` above `L` leaves: `L / 2^z` nodes on level `z`, one call each. -/
theorem runs_merkle {P : Bytes} (first : ℕ) (hP : P.length ≤ PAD) :
    ∀ (height : ℕ) (leaves : List Bytes), (∀ v ∈ leaves, v.length ≤ N) →
      Runs (merkle P first height leaves) fun levels n ↦
        (∀ lvl ∈ levels, ∀ v ∈ lvl, v.length ≤ N) ∧
          (levels.getLastD []).length = leaves.length / 2 ^ height ∧
          n = merkleCalls leaves.length height
  | 0, leaves, h => Runs.pure _ ⟨by simpa using h, by simp, rfl⟩
  | height + 1, leaves, h => by
    rw [merkle]
    refine (runs_merkle first hP height leaves h).bind fun levels n hl ↦ ?_
    have hlow : ∀ k, (levels.getLastD [] |>.getD k []).length ≤ PAD := fun k ↦ by
      rcases getD_mem_or (levels.getLastD []) k [] with hk | hk
      · rcases getLastD_mem_or levels [] with hm | hm
        · exact (hl.1 _ hm _ hk).trans N_le_PAD
        · rw [hm] at hk
          cases hk
      · rw [hk]
        exact Nat.zero_le _
    refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 1) _ fun j _ ↦
      runs_node _ _ hP (hlow _) (hlow _)).bind fun high m hh ↦ Runs.pure _ ⟨?_, ?_, ?_⟩
    · intro lvl hlvl v hv
      rcases List.mem_append.mp hlvl with hlvl | hlvl
      · exact hl.1 lvl hlvl v hv
      · rw [List.mem_singleton.mp hlvl] at hv
        exact (Forall₂.mem hh.1 v hv).le
    · rw [List.getLastD_concat, ← hh.1.length_eq, List.length_range, hl.2.1, Nat.div_div_eq_div_mul,
        Nat.pow_succ]
    · rw [hh.2, merkleCalls, hl.2.2, hl.2.1, sum_map_const, List.length_range, Nat.mul_one,
        Nat.add_zero, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- A climb along a path of siblings of at most `PAD` bytes: one call per sibling. -/
theorem runs_climb {P value : Bytes} (e : ℕ) (path : List Bytes) (hP : P.length ≤ PAD)
    (hv : value.length = N) (hpath : ∀ s ∈ path, s.length ≤ PAD) :
    Runs (climb P value e path) fun v n ↦ v.length = N ∧ n = path.length := by
  unfold climb
  refine (Runs.foldlM (fun v : Bytes ↦ v.length = N) 1 _ value ?_ hv).mono fun _ _ h ↦
    ⟨h.1, by rw [h.2, List.length_zipIdx, Nat.mul_one]⟩
  rintro ⟨s, z⟩ hs v hv'
  have hs' := hpath s (List.fst_mem_of_mem_zipIdx hs)
  have hv'' : v.length ≤ PAD := hv' ▸ N_le_PAD
  dsimp only
  split
  · exact runs_node _ _ hP hv'' hs'
  · exact runs_node _ _ hP hs' hv''

end leanXmss.Spec.Calls
