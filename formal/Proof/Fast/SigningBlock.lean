module

public import Fast.SigningBlock
public import Proof.Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec

theorem SigningBlock.select_lower (parallel : Bool) (previous : Option SigningBlock) (sk : SecretKey) (e : Nat) :
    (SigningBlock.select parallel previous sk e).lower =
      levels sk.P sk.S (blockStart CACHED e) (2 ^ CACHED) CACHED := by
  cases previous with
  | none => exact levelsWith_eq _ _ _ _ _ _
  | some block =>
    simp only [select, lookup]
    by_cases h : block.first = blockStart CACHED e ∧ block.P = sk.P ∧ block.S = sk.S
    · rw [ite_eq_left h]
      exact block.valid.trans (by rw [levelsWith_eq, h.1, h.2.1, h.2.2])
    · rw [ite_eq_right h]
      exact levelsWith_eq _ _ _ _ _ _

/-- The overlapped schedule returns the same result and the same block as
searching first and selecting a block only on success. -/
theorem SigningBlock.prepare_eq (parallel : Bool) (previous : Option SigningBlock) (limit : Nat)
    (sk : SecretKey) (e : Nat) (search : Unit → ParallelSearch.Result) :
    prepare parallel previous limit sk e search =
      ((search ()).1.map (·, select parallel previous sk e), (search ()).2) := by
  simp only [prepare, select]
  cases lookup previous sk (blockStart CACHED e) with
  | some block => rfl
  | none =>
    dsimp only
    split
    · rename_i h
      obtain ⟨rfl, _, hp, _, _⟩ := h
      simp only [BlockTree.parallelWith_eq, build, levelsWith, hp, Nat.le_refl, and_self, ↓reduceIte]
      rfl
    · rfl

attribute [local irreducible] keccak randomizerTries signatureWithPath levels

/-- Independent of the request history, including block changes, key changes and exhaustion. -/
theorem signCachedUsing_eq (parallel : Bool) (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) :
    (signCachedUsing parallel previous limit sk e m).1 = signTriesWith limit CACHED H (2 ^ H) sk e m := by
  unfold signCachedUsing signTriesWith
  split
  · rfl
  · simp only [SigningBlock.prepare_eq, ParallelSearch.randomizerTriesUsing_eq]
    generalize randomizerTries sk.P sk.root e m _ limit 0 = result
    rcases result with ⟨_ | ⟨R, ds⟩, tries⟩
    · rfl
    · simp only [SigningBlock.select_lower, Option.map_some, signatureBytes, pathWith_full]

theorem signCached_eq (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) :
    (signCached previous limit sk e m).1 = signTriesWith limit CACHED H (2 ^ H) sk e m :=
  signCachedUsing_eq false previous limit sk e m

theorem signCachedUsing_full (parallel : Bool) (previous : Option SigningBlock) (sk : SecretKey) (e : Nat) (m : Bytes) :
    (signCachedUsing parallel previous ATTEMPTS sk e m).1.1 = sign sk e m := by
  rw [signCachedUsing_eq]
  unfold signTriesWith sign
  split
  · rfl
  · dsimp only
    generalize randomizerTries sk.P sk.root e m _ ATTEMPTS 0 = result
    rcases result with ⟨_ | ⟨R, ds⟩, tries⟩ <;> rfl

theorem signCached_full (previous : Option SigningBlock) (sk : SecretKey) (e : Nat) (m : Bytes) :
    (signCached previous ATTEMPTS sk e m).1.1 = sign sk e m :=
  signCachedUsing_full false previous sk e m

end leanXMSS.Fast
