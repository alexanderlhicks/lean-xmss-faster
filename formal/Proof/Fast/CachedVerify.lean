module

public import Fast.CachedVerify
public import Proof.Fast.BatchVerify

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem UpperPath.same_iff (p q : UpperPath) : p.same q = true ↔ p = q := by
  rcases p with ⟨a, i, ⟨u, v, w⟩, b⟩
  rcases q with ⟨a', i', ⟨u', v', w'⟩, b'⟩
  simp only [UpperPath.same, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl
  · intro h
    cases h
    simp

namespace CachedVerify

theorem checkPacked_eq (p : UpperPath) (expected : Node) (cache : PathCache) :
    checkPacked p expected cache = check p (writeNode expected) cache := by
  have he : matchesRoot expected = (· == writeNode expected) := by
    funext actual
    rw [matchesRoot_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
  unfold checkPacked check
  rw [he]

theorem check_eq (p : UpperPath) (expected : Bytes) (cache : PathCache) :
    (check p expected cache).1 = (p.root == expected) := by
  unfold check checkWith
  have store_eq (c : PathCache) :
      (checkHeader.store p (verifyHeader p.seed TREE 0) rfl (· == expected) c).1 = (p.root == expected) := by
    unfold checkHeader.store UpperPath.root
    dsimp only
    split <;> simp_all
  cases cache with
  | none => exact store_eq _
  | some old =>
    rw [checkHeader]
    split
    · rename_i h
      rw [UpperPath.same_iff] at h
      rw [h, old.valid]
    · exact store_eq _

theorem check_reject (p : UpperPath) (expected : Bytes) (cache : PathCache) :
    (check p expected cache).1 = false → (check p expected cache).2 = cache := by
  unfold check checkWith
  have store_reject (c : PathCache) :
      (checkHeader.store p (verifyHeader p.seed TREE 0) rfl (· == expected) c).1 = false →
        (checkHeader.store p (verifyHeader p.seed TREE 0) rfl (· == expected) c).2 = c := by
    unfold checkHeader.store
    dsimp only
    split <;> simp
  cases cache with
  | none => exact store_reject _
  | some old =>
    rw [checkHeader]
    split
    · exact fun _ ↦ rfl
    · exact store_reject _

/-- Splitting a path consumes the same siblings and address bits as
the original loop, regardless of the starting offset or height. -/
theorem split_climb (sig : ByteArray) (header : Packed) (lower upper z index : Nat)
    (value : Node) (i : Nat) :
    climbLoop (Signature.pop sig) header (lower + upper) z index value i =
      climbLoop (Signature.pop sig) header upper (z + lower) (index / 2 ^ lower)
        (climbLoop (Signature.pop sig) header lower z index value i) (i + lower * N) := by
  induction lower generalizing z index value i with
  | zero => simp [climbLoop]
  | succ n ih =>
    rw [Nat.succ_add, climbLoop.eq_2, climbLoop.eq_2]
    simp only [Signature.pop] at ih ⊢
    rw [ih]
    simp only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.succ_mul n N]
    rw [Nat.mul_comm 2, show z + 1 + n = z + (n + 1) by omega,
      show i + N + n * N = i + (n * N + N) by omega]

theorem upper_eq (seed : Bytes) (index : Nat) (leaf : Node) (sig : ByteArray) (offset : Nat) :
    (upper seed index leaf sig offset).root =
      climbWith (Signature.pop sig) seed leaf index offset := by
  unfold upper upperWith UpperPath.root UpperPath.rootWith climbWith
  dsimp only
  simp only [climbBuffer_eq, climbPath_eq]
  rw [show H = CACHED + (H - CACHED) by decide, split_climb]
  simp only [Nat.zero_add, Signature.climbLoop_eq, ByteArray.data_extract, Array.toList_extract,
    List.extract, List.drop_zero, Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (by simp)]

end CachedVerify

theorem verifyCached_headers_eq (x : Verification) (cache : PathCache) :
    verifyCached x cache =
      verifyPacked x.pk x.index x.message x.signature (false, cache) fun expected seed input offset ↦
        let leaf := VerifyCompression.digest input
        CachedVerify.checkPacked (CachedVerify.upper seed x.index leaf x.signature offset) expected cache := by
  unfold verifyCached
  rw [verifyHeaders_eq]
  rfl

theorem verifyCached_eq (x : Verification) (cache : PathCache) :
    (verifyCached x cache).1 = x.verify := by
  unfold Verification.verify
  rw [verifyCached_headers_eq, verifyBuffer_headers_eq]
  unfold verifyPacked verifyWithKey verifyAfterDigest verifyRequest
  split
  · rfl
  · dsimp only
    split
    · rfl
    · rw [CachedVerify.checkPacked_eq, CachedVerify.check_eq, CachedVerify.upper_eq,
        checkPackedRoot_eq, checkBuffer_eq, checkPrepared_eq]

/-- Invalid requests cannot evict a previously verified path. -/
theorem verifyCached_reject (x : Verification) (cache : PathCache) :
    (verifyCached x cache).1 = false → (verifyCached x cache).2 = cache := by
  rw [verifyCached_headers_eq]
  unfold verifyPacked verifyWithKey verifyAfterDigest verifyRequest
  split
  · exact fun _ ↦ rfl
  · dsimp only
    split
    · exact fun _ ↦ rfl
    · rw [CachedVerify.checkPacked_eq]
      exact CachedVerify.check_reject _ _ _

end leanXMSS.Fast
