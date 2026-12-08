module

public import Proof.Signing.Generic
public import Mathlib.Data.Nat.Bitwise
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# A returned signature verifies, under any fixed hash

The scheme over a fixed hash `f` (in `Id`) whose outputs have at least `N` bytes, a fixed
permutation for one (`Gen` with `M = Id`): a signature that the signer returns under the key of a
seed verifies under the public key of that seed (`verify_signTries`). The signed chains lead to the
ends of the one-time key, whose leaf is the leaf of the tree at the leaf index; the path holds the
siblings of the nodes above it, the levels below `CACHED` rebuilt by the signer and the levels from
`CACHED` up read from the key, so climbing reaches the root. The tree is `tree`: `merkle` builds its
levels (`merkle_run`).
-/

namespace leanXmss.Spec.Gen

open Calls

section Fixed

variable (f : Bytes → Id Bytes)

/-! ### Blocks -/

theorem th_run (P a x : Bytes) : (th f P a x).run = (f (pad P ++ a ++ x)).run.take N := rfl

theorem th_length (hf : ∀ d, N ≤ (f d).run.length) (P a x : Bytes) :
    (th f P a x).run.length = N := by
  rw [th_run, List.length_take]
  exact Nat.min_eq_left (hf _)

theorem chain_run (P : Bytes) (e i : ℕ) (v : Bytes) (s t : ℕ) :
    (chain f P e i v s t).run = (List.range' s (t - s)).foldl
      (fun v j ↦ (th f P (adrs CHAIN 0 e j) (pad v ++ le 16 i)).run) v := by
  rw [chain, List.idRun_foldlM]

theorem chain_compose (P : Bytes) (e i : ℕ) (v : Bytes) {s x t : ℕ} (hs : s ≤ x) (hx : x ≤ t) :
    (chain f P e i (chain f P e i v s x).run x t).run = (chain f P e i v s t).run := by
  rw [chain_run, chain_run, chain_run, ← List.foldl_append]
  congr 1
  have h := List.range'_append (s := s) (m := x - s) (n := t - x) (step := 1)
  rw [Nat.one_mul, Nat.add_sub_cancel' hs] at h
  rw [h]
  congr 1
  omega

theorem chain_length (hf : ∀ d, N ≤ (f d).run.length) (P : Bytes) (e i : ℕ) {v : Bytes}
    (hv : v.length = N) (s t : ℕ) : (chain f P e i v s t).run.length = N := by
  rw [chain_run]
  generalize List.range' s (t - s) = l
  induction l generalizing v with
  | nil => exact hv
  | cons j l ih => exact ih (th_length f hf _ _ _)

theorem wotsPk_run (P S : Bytes) (e : ℕ) :
    (wotsPk f P S e).run = (leaf f P e ((List.range V).map fun i ↦
      (chain f P e i (secret f P S e i).run 0 (W - 1)).run)).run := by
  simp only [wotsPk, Id.run_bind, List.idRun_mapM]

/-! ### The tree -/

/-- Node `j` of level `z` of the tree over the one-time keys of `P` and `S`. -/
def tree (P S : Bytes) : ℕ → ℕ → Bytes
  | 0, j => (wotsPk f P S j).run
  | z + 1, j => (node f P (z + 1) j (tree P S z (2 * j)) (tree P S z (2 * j + 1))).run

theorem tree_length (hf : ∀ d, N ≤ (f d).run.length) (P S : Bytes) (z j : ℕ) :
    (tree f P S z j).length = N := by
  cases z with
  | zero => rw [tree, wotsPk_run]; exact th_length f hf _ _ _
  | succ z => rw [tree]; exact th_length f hf _ _ _

theorem two_mul_div_pow {first h : ℕ} (hd : 2 ^ (h + 1) ∣ first) :
    2 * (first / 2 ^ (h + 1)) = first / 2 ^ h := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (by positivity), pow_succ, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity)]

theorem getD_map_range {α : Type} (g : ℕ → α) {n j : ℕ} (hj : j < n) (d : α) :
    ((List.range n).map g).getD j d = g j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- The levels that `merkle` builds over the leaves of the tree from `first` on, `first` a multiple
of `2^h`: level `z` holds the nodes of level `z` from `first / 2^z` on. -/
theorem merkle_run (P S : Bytes) : ∀ (h first len : ℕ), 2 ^ h ∣ first →
    (merkle f P first h ((List.range len).map fun j ↦ tree f P S 0 (first + j))).run =
      (List.range (h + 1)).map fun z ↦
        (List.range (len / 2 ^ z)).map fun j ↦ tree f P S z (first / 2 ^ z + j)
  | 0, first, len, _ => by
    simp [merkle]
  | h + 1, first, len, hd => by
    have hd' : 2 ^ h ∣ first := (pow_dvd_pow 2 (Nat.le_succ h)).trans hd
    rw [merkle]
    simp only [Id.run_bind, Id.run_pure, List.idRun_mapM]
    rw [merkle_run P S h first len hd', List.range_succ (n := h + 1), List.map_append]
    congr 1
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
      List.length_map, List.length_range, Nat.div_div_eq_div_mul, ← pow_succ,
      List.map_singleton]
    congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    have hj' := List.mem_range.mp hj
    have hlt : 2 * j + 1 < len / 2 ^ h := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hj'
      omega
    rw [getD_map_range _ (by omega), getD_map_range _ hlt, tree, Nat.mul_add,
      two_mul_div_pow hd]
    rfl

/-! ### Key generation -/

/-- The levels of the tree of height `h`. -/
def levels (P S : Bytes) (h : ℕ) : List (List Bytes) :=
  (List.range (h + 1)).map fun z ↦ (List.range (2 ^ h / 2 ^ z)).map fun j ↦ tree f P S z j

theorem keygenWith_run (seed : Bytes) (h c : ℕ) :
    (keygenWith f (2 ^ h) h c seed).run =
      let S := (f (TAG ++ seed)).run
      let P := (parameter f S).run
      (tree f P S h 0 ++ P, ⟨S, P, tree f P S h 0, (levels f P S h).drop c⟩) := by
  simp only [keygenWith, schemeSeed, Id.run_bind, Id.run_pure, List.idRun_mapM]
  have hleaves : ∀ (P S : Bytes), ((List.range (2 ^ h)).map fun e ↦ (wotsPk f P S e).run) =
      (List.range (2 ^ h)).map fun j ↦ tree f P S 0 (0 + j) := by
    intro P S
    refine List.map_congr_left fun j _ ↦ ?_
    rw [Nat.zero_add, tree]
  rw [hleaves, merkle_run f _ _ h 0 (2 ^ h) (dvd_zero _)]
  have hl : ∀ P S, ((List.range (h + 1)).map fun z ↦
      (List.range (2 ^ h / 2 ^ z)).map fun j ↦ tree f P S z (0 / 2 ^ z + j)) = levels f P S h := by
    intro P S
    simp only [levels, Nat.zero_div, Nat.zero_add]
  have hroot : ∀ P S, ((levels f P S h).getD h []).getD 0 [] = tree f P S h 0 := by
    intro P S
    rw [levels, getD_map_range _ (Nat.lt_succ_self h), Nat.div_self (by positivity),
      getD_map_range _ Nat.one_pos]
  simp only [hl, hroot]

/-! ### Indices -/

/-- Flipping the last bit stays in a block of even size. -/
theorem xor_one_div (a : ℕ) {b : ℕ} (hb : 0 < b) (h2 : 2 ∣ b) : Nat.xor a 1 / b = a / b := by
  have hb2 : b % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
  have hr : a % b % 2 = a % 2 := Nat.mod_mod_of_dvd a h2
  have hlt := Nat.mod_lt a hb
  have hdm := Nat.div_add_mod a b
  generalize a % b = r at hr hlt hdm
  generalize hq : a / b = q at hdm
  rcases Nat.even_or_odd a with ha | ha
  · have ha2 : a % 2 = 0 := Nat.even_iff.mp ha
    rw [show Nat.xor a 1 = a ^^^ 1 from rfl, Nat.xor_one_of_even ha]
    have : a + 1 = (r + 1) + b * q := by omega
    rw [this, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
    rw [show Nat.xor a 1 = a ^^^ 1 from rfl, Nat.xor_one_of_odd ha]
    have : a - 1 = (r - 1) + b * q := by omega
    rw [this, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem xor_one_lt {a b : ℕ} (hab : a < b) (h2 : 2 ∣ b) : Nat.xor a 1 < b := by
  have hb : 0 < b := by omega
  have h := xor_one_div a hb h2
  rw [Nat.div_eq_of_lt hab] at h
  by_contra hc
  have := Nat.div_pos (Nat.le_of_not_lt hc) hb
  omega

theorem getD_drop {α : Type} (l : List α) (c i : ℕ) (d : α) :
    (l.drop c).getD i d = l.getD (c + i) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-! ### The path -/

/-- The path of leaf `e`: the siblings of the nodes above the leaf. -/
theorem pathWith_run (P S root : Bytes) {c h e : ℕ} (he : e < 2 ^ h) :
    (pathWith f c h ⟨S, P, root, (levels f P S h).drop c⟩ e).run =
      (List.range h).map fun z ↦ tree f P S z (Nat.xor (e / 2 ^ z) 1) := by
  simp only [pathWith, Id.run_bind, Id.run_pure, List.idRun_mapM]
  have hleaves : ((List.range (2 ^ c)).map fun j ↦ (wotsPk f P S (e / 2 ^ c * 2 ^ c + j)).run) =
      (List.range (2 ^ c)).map fun j ↦ tree f P S 0 (e / 2 ^ c * 2 ^ c + j) :=
    List.map_congr_left fun j _ ↦ by rw [tree]
  rw [hleaves, merkle_run f P S c _ (2 ^ c) (Nat.dvd_mul_left _ _)]
  refine List.map_congr_left fun z hz ↦ ?_
  have hz' := List.mem_range.mp hz
  split_ifs with hzc
  · rw [getD_map_range _ (by omega : z < c + 1)]
    have hB2 : 2 ∣ 2 ^ (c - z) := dvd_pow_self 2 (by omega)
    have hB : 0 < 2 ^ (c - z) := by positivity
    have hpow : 2 ^ c = 2 ^ z * 2 ^ (c - z) := by rw [← pow_add]; congr 1; omega
    have hfirst : e / 2 ^ c * 2 ^ c / 2 ^ z = e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, show e / 2 ^ z / 2 ^ (c - z) * (2 ^ z * 2 ^ (c - z)) =
        2 ^ z * (e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z)) by ring,
        Nat.mul_div_cancel_left _ (by positivity)]
    have h2c : 2 ^ c / 2 ^ z = 2 ^ (c - z) := Nat.pow_div (by omega) (by norm_num)
    rw [h2c, hfirst]
    have hxd := xor_one_div (e / 2 ^ z) hB hB2
    have hmod := Nat.div_add_mod (Nat.xor (e / 2 ^ z) 1) (2 ^ (c - z))
    have hml := Nat.mod_lt (Nat.xor (e / 2 ^ z) 1) hB
    rw [hxd] at hmod
    generalize Nat.xor (e / 2 ^ z) 1 % 2 ^ (c - z) = r at hmod hml
    rw [Nat.mul_comm] at hmod
    generalize e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z) = t at hmod ⊢
    rw [getD_map_range _ (by omega)]
    congr 1
    omega
  · rw [getD_drop, Nat.add_sub_cancel' (by omega), levels, getD_map_range _ (by omega : z < h + 1),
      Nat.pow_div (by omega) (by norm_num)]
    have hlt : e / 2 ^ z < 2 ^ (h - z) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
      exact he
    rw [getD_map_range _ (xor_one_lt hlt (dvd_pow_self 2 (by omega)))]

/-! ### Climbing -/

theorem zipIdx_map_range {α : Type} (g : ℕ → α) (n : ℕ) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i ↦ (g i, i) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zipIdx]

/-- Climbing from the leaf at `e` with the siblings of the nodes above it reaches the node above it
at level `n`. -/
theorem climb_run (P S : Bytes) (e : ℕ) : ∀ n,
    (climb f P (tree f P S 0 e) e
      ((List.range n).map fun z ↦ tree f P S z (Nat.xor (e / 2 ^ z) 1))).run =
      tree f P S n (e / 2 ^ n) := by
  intro n
  rw [climb, List.idRun_foldlM, zipIdx_map_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_singleton,
      List.foldl_cons, List.foldl_nil]
    dsimp only
    have hdiv : e / 2 ^ (n + 1) = e / 2 ^ n / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [tree, hdiv]
    generalize e / 2 ^ n = a
    split_ifs with ha
    · rw [show Nat.xor a 1 = a ^^^ 1 from rfl, Nat.xor_one_of_even (Nat.even_iff.mpr ha),
        show 2 * (a / 2) = a by omega]
    · rw [show Nat.xor a 1 = a ^^^ 1 from rfl,
        Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega)), show 2 * (a / 2) = a - 1 by omega,
        show a - 1 + 1 = a by omega]

/-! ### Bytes -/

theorem chunks_flatten {n : ℕ} (hn : 0 < n) :
    ∀ L : List Bytes, (∀ x ∈ L, x.length = n) → chunks L.flatten n = L
  | [], _ => by simp [chunks, List.toChunks]
  | x :: L, hL => by
    have hx := hL x List.mem_cons_self
    have hne : x ++ L.flatten ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      omega
    rw [List.flatten_cons, chunks, toChunks_eq_cons n hn _ hne, List.take_left' hx,
      List.drop_left' hx, ← chunks, chunks_flatten hn L fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)]

theorem flatten_length (L : List Bytes) (hL : ∀ v ∈ L, v.length = N) :
    L.flatten.length = L.length * N := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.flatten_cons, List.length_append, hL v List.mem_cons_self,
      ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-! ### Searching -/

theorem searchTries_some (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ (a c : ℕ) {R : Bytes} {x : List ℕ}, (searchTries f P e m R0 a c).run.1 = some (R, x) →
      R.length = N ∧ x = digits (digest f P e m R).run ∧ x.sum = T
  | 0, c, R, x, h => by simp [searchTries] at h
  | a + 1, c, R, x, h => by
    simp only [searchTries, Id.run_bind] at h
    split_ifs at h with hs
    · simp only [Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_length _ _, rfl, hs⟩
    · rw [Id.run_map] at h
      exact searchTries_some P e m R0 a (c + 1) h

/-! ### Signing -/

/-- A signature that the signer returns under the key of key generation: the randomizer, the opened
chains and the path. -/
theorem signTriesWith_some {A c h : ℕ} (P S : Bytes) {e : ℕ} {m sig : Bytes}
    (hsig : (signTriesWith f A c h (2 ^ h) ⟨S, P, tree f P S h 0, (levels f P S h).drop c⟩ e m).run.1 =
      some sig) :
    e < 2 ^ h ∧ m.length = MSG_LEN ∧ ∃ R x, R.length = N ∧ x = digits (digest f P e m R).run ∧
      x.sum = T ∧ sig = le 4 e ++ R ++
        ((List.range V).map fun i ↦ (chain f P e i (secret f P S e i).run 0 (x.getD i 0)).run).flatten ++
        ((List.range h).map fun z ↦ tree f P S z (Nat.xor (e / 2 ^ z) 1)).flatten := by
  unfold signTriesWith at hsig
  split_ifs at hsig with hcond
  · simp at hsig
  · have hm : m.length = MSG_LEN := by
      by_contra hc
      exact hcond (Or.inl hc)
    have he : e < 2 ^ h := by
      by_contra hc
      exact hcond (Or.inr (Nat.le_of_not_lt hc))
    simp only [Id.run_bind, Id.run_map] at hsig
    generalize hr : (searchTries f P e m _ A 0).run = r at hsig
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · simp at hsig
    · obtain ⟨hR, hx, hs⟩ := searchTries_some f P e m _ A 0 (by rw [hr])
      simp only [Id.run_bind, Id.run_pure, List.idRun_mapM, Option.some.injEq] at hsig
      rw [pathWith_run f P S _ he] at hsig
      exact ⟨he, hm, R, x, hR, hx, hs, hsig.symm⟩

/-! ### Verifying -/

variable (hf : ∀ d, N ≤ (f d).run.length)
include hf

/-- The parts of a signature that the signer returns verify under the root and the parameter. -/
theorem verify_parts (P S : Bytes) (hP : P.length = N) {e : ℕ} (he : e < 2 ^ H) {m R : Bytes}
    (hm : m.length = MSG_LEN) (hR : R.length = N) {x : List ℕ}
    (hx : x = digits (digest f P e m R).run) (hs : x.sum = T) :
    (verify f (tree f P S H 0 ++ P) m (le 4 e ++ R ++
      ((List.range V).map fun i ↦ (chain f P e i (secret f P S e i).run 0 (x.getD i 0)).run).flatten ++
      ((List.range H).map fun z ↦ tree f P S z (Nat.xor (e / 2 ^ z) 1)).flatten)).run = true := by
  generalize hvals : ((List.range V).map fun i ↦
    (chain f P e i (secret f P S e i).run 0 (x.getD i 0)).run) = vals
  generalize hpth : ((List.range H).map fun z ↦ tree f P S z (Nat.xor (e / 2 ^ z) 1)) = pth
  have hroot := tree_length f hf P S H 0
  have hvl : ∀ v ∈ vals, v.length = N := by
    rw [← hvals]
    intro v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
    exact chain_length f hf _ _ _ (th_length f hf _ _ _) _ _
  have hpl : ∀ v ∈ pth, v.length = N := by
    rw [← hpth]
    intro v hv
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
    exact tree_length f hf _ _ _ _
  have hvlen : vals.flatten.length = V * N := by
    rw [flatten_length vals hvl, ← hvals, List.length_map, List.length_range]
  have hplen : pth.flatten.length = H * N := by
    rw [flatten_length pth hpl, ← hpth, List.length_map, List.length_range]
  have hsig : (le 4 e ++ R ++ vals.flatten ++ pth.flatten).length = SIG := by
    simp only [List.length_append, le_length, hR, hvlen, hplen]
    rfl
  have hpk : (tree f P S H 0 ++ P).length = 2 * N := by
    rw [List.length_append, hroot, hP, Nat.two_mul]
  have h4 : (le 4 e ++ R ++ vals.flatten ++ pth.flatten).take 4 = le 4 e := by
    rw [List.append_assoc, List.append_assoc, List.take_left' (le_length 4 e)]
  have hR' : ((le 4 e ++ R ++ vals.flatten ++ pth.flatten).drop 4).take N = R := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' (le_length 4 e), List.take_left' hR]
  have hv' : ((le 4 e ++ R ++ vals.flatten ++ pth.flatten).drop (4 + N)).take (V * N) =
      vals.flatten := by
    rw [List.append_assoc (le 4 e ++ R), List.drop_left' (by rw [List.length_append, le_length, hR]),
      List.take_left' hvlen]
  have hp' : (le 4 e ++ R ++ vals.flatten ++ pth.flatten).drop (4 + N + V * N) = pth.flatten :=
    List.drop_left' (by rw [List.length_append, List.length_append, le_length, hR, hvlen])
  have he' : ofLe (le 4 e) = e := by
    rw [ofLe_le, Nat.mod_eq_of_lt]
    exact he.trans_eq (by norm_num [H])
  have hxd : ∀ i, x.getD i 0 ≤ W - 1 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases hxi : x[i]? with
    | none => exact Nat.zero_le _
    | some a =>
      have := digits_lt _ a (hx ▸ List.mem_of_getElem? hxi)
      simp only [Option.getD_some]
      omega
  have hends : ((chunks vals.flatten N).zipIdx.map fun (p : Bytes × ℕ) ↦
      (chain f P e p.2 p.1 (x.getD p.2 0) (W - 1)).run) =
      (List.range V).map fun i ↦ (chain f P e i (secret f P S e i).run 0 (W - 1)).run := by
    rw [chunks_flatten (by decide) vals hvl, ← hvals, zipIdx_map_range, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    exact chain_compose f P e i _ (Nat.zero_le _) (hxd i)
  have hleaf : (leaf f P e ((List.range V).map fun i ↦
      (chain f P e i (secret f P S e i).run 0 (W - 1)).run)).run = tree f P S 0 e := by
    rw [tree, wotsPk_run]
  have hclimb : (climb f P (tree f P S 0 e) e (chunks pth.flatten N)).run = tree f P S H 0 := by
    rw [chunks_flatten (by decide) pth hpl, ← hpth, climb_run, Nat.div_eq_of_lt he]
  unfold verify
  rw [ite_eq_right (by rw [hpk, hm, hsig]; simp)]
  simp only [Id.run_bind, List.take_left' hroot, List.drop_left' hroot, h4, hR', hv', hp', he',
    ← hx]
  rw [ite_eq_right (by rw [hs]; simp)]
  simp only [Id.run_bind, Id.run_pure, List.idRun_mapM, hends, hleaf, hclimb, beq_self_eq_true]

/-- **A signature that the signer returns verifies**, under the keys of the seed, whatever the hash
(of outputs of at least `N` bytes). -/
theorem verify_signTries (seed : Bytes) (e : ℕ) (m sig : Bytes)
    (h : (signTries f (keygen f seed).run.2 e m).run.1 = some sig) :
    (verify f (keygen f seed).run.1 m sig).run = true := by
  rw [keygen, keygenWith_run] at h ⊢
  rw [signTries] at h
  obtain ⟨he, hm, R, x, hR, hx, hs, rfl⟩ := signTriesWith_some f _ _ h
  exact verify_parts f hf _ _ (th_length f hf _ _ _) he hm hR hx hs

end Fixed

end leanXmss.Spec.Gen
