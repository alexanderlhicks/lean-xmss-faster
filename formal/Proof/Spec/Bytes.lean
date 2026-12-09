module

public import Scheme.Spec
public import Proof.Generic.HashSignatures

@[expose] public section

/-!
# Little-endian bytes

The spec's `le` and `ofLe` (`Scheme/Spec.lean`) and the proofs' `littleEndianBytes`
(`Proof/Generic/HashSignatures.lean`): `littleEndianBytes n v = le n v.toNat`, and `le n` reads back
by `ofLe` modulo `256^n`.
-/

namespace leanXmss.Spec

theorem le_length (n x : ℕ) : (le n x).length = n := by simp [le]

theorem le_zero (x : ℕ) : le 0 x = [] := rfl

theorem le_succ (n x : ℕ) : le (n + 1) x = x.toUInt8 :: le n (x / 256) := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

theorem le_append (a b x : ℕ) : le (a + b) x = le a x ++ le b (x / 256 ^ a) := by
  induction a generalizing x with
  | zero => simp [le_zero]
  | succ a ih =>
    rw [Nat.add_right_comm, le_succ, le_succ, ih, pow_succ', ← Nat.div_div_eq_div_mul]
    rfl

theorem take_le {k n : ℕ} (h : k ≤ n) (x : ℕ) : (le n x).take k = le k x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [le_append, List.take_append_of_le_length (by rw [le_length]), List.take_of_length_le
    (by rw [le_length])]

theorem drop_le (a b x : ℕ) : (le (a + b) x).drop a = le b (x / 256 ^ a) := by
  rw [le_append, List.drop_append_of_le_length (by rw [le_length]), List.drop_of_length_le
    (by rw [le_length]), List.nil_append]

theorem ofLe_cons (b : UInt8) (l : Bytes) : ofLe (b :: l) = b.toNat + 256 * ofLe l := rfl

theorem ofLe_lt (l : Bytes) : ofLe l < 256 ^ l.length := by
  induction l with
  | nil => simp [ofLe]
  | cons b l ih =>
    rw [ofLe_cons, List.length_cons, pow_succ']
    have := b.toNat_lt
    omega

theorem le_ofLe (l : Bytes) : le l.length (ofLe l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, le_succ, ofLe_cons]
    have hb := b.toNat_lt
    have h1 : (b.toNat + 256 * ofLe l).toUInt8 = b := by
      apply UInt8.toNat_inj.mp; simp
    have h2 : (b.toNat + 256 * ofLe l) / 256 = ofLe l := by omega
    rw [h1, h2, ih]

theorem le_ofLe_of_length {n : ℕ} {l : Bytes} (h : l.length = n) : le n (ofLe l) = l := by
  subst h; exact le_ofLe l

theorem ofLe_le (n x : ℕ) : ofLe (le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [le_zero, ofLe, Nat.mod_one]
  | succ n ih =>
    rw [le_succ, ofLe_cons, ih, pow_succ', Nat.mod_mul]
    simp

theorem le_mod (n x : ℕ) : le n (x % 256 ^ n) = le n x := by
  rw [← ofLe_le, le_ofLe_of_length (le_length _ _)]

theorem le_eq_le_iff {n x y : ℕ} : le n x = le n y ↔ x % 256 ^ n = y % 256 ^ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ofLe_le, ← ofLe_le, h]
  · rw [← le_mod, h, le_mod]

theorem le_inj {n x y : ℕ} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : le n x = le n y) : x = y := by
  rw [le_eq_le_iff, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

theorem pow256 (n : ℕ) : (2 : ℕ) ^ (8 * n) = 256 ^ n := by rw [pow_mul]; norm_num

/-- The proofs' little-endian bytes of a bit vector are the spec's bytes of its number. -/
theorem littleEndianBytes_eq (n : ℕ) (v : BitVec (8 * n)) :
    HashSig.littleEndianBytes n v = le n v.toNat := by
  refine List.ext_getElem (by simp [HashSig.littleEndianBytes, le_length]) fun i h1 h2 ↦ ?_
  apply UInt8.toNat_inj.mp
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn, UInt8.toNat_ofBitVec,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, le, List.getElem_map,
    List.getElem_range]
  rw [pow256]
  simp

/-- The bit vector of `n` bytes read as a little-endian number. -/
def ofBytes (n : ℕ) (l : Bytes) : BitVec (8 * n) := BitVec.ofNat (8 * n) (ofLe l)

theorem toNat_ofBytes (n : ℕ) (l : Bytes) : (ofBytes n l).toNat = ofLe l % 256 ^ n := by
  simp [ofBytes, pow256]

theorem le_ofBytes {n : ℕ} {l : Bytes} (h : l.length = n) : le n (ofBytes n l).toNat = l := by
  rw [toNat_ofBytes, le_mod, le_ofLe_of_length h]

theorem ofBytes_le (n : ℕ) (v : BitVec (8 * n)) : ofBytes n (le n v.toNat) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofBytes, ofLe_le, Nat.mod_mod, Nat.mod_eq_of_lt (by rw [← pow256]; exact v.isLt)]

theorem le_toNat_inj {n : ℕ} {v w : BitVec (8 * n)} (h : le n v.toNat = le n w.toNat) : v = w := by
  rw [← ofBytes_le n v, h, ofBytes_le]

end leanXmss.Spec
