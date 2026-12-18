module

public import Fast.SigningBlock
public import Proof.Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec

/-- The block the overlapped schedule retains: the cached one when it matches the request,
otherwise a fresh one. -/
def SigningBlock.select (parallel : Bool) (previous : Option SigningBlock) (sk : SecretKey)
    (e : Nat) : SigningBlock :=
  match lookup previous sk (min CACHED sk.b) (blockStart (min CACHED sk.b) e) with
  | some block => block
  | none => build parallel sk (min CACHED sk.b) (blockStart (min CACHED sk.b) e)

theorem SigningBlock.lower_eq (block : SigningBlock) :
    block.lower = levels block.P block.S block.first (2 ^ block.c) block.c :=
  block.valid.trans (levelsWith_eq _ _ _ _ _ _)

theorem SigningBlock.lookup_fields {previous : Option SigningBlock} {sk : SecretKey} {c first : Nat}
    {block : SigningBlock} (h : lookup previous sk c first = some block) :
    block.c = c ∧ block.first = first ∧ block.P = sk.P ∧ block.S = sk.S := by
  cases previous with
  | none => cases h
  | some old =>
    simp only [lookup] at h
    split at h
    · rename_i hf
      cases h
      exact hf
    · cases h

/-- Whatever the cache held, the retained block carries the lower tree of the current request. -/
theorem SigningBlock.select_lower (parallel : Bool) (previous : Option SigningBlock) (sk : SecretKey) (e : Nat) :
    (select parallel previous sk e).lower =
      levels sk.P sk.S (blockStart (min CACHED sk.b) e) (2 ^ min CACHED sk.b) (min CACHED sk.b) := by
  unfold select
  split
  · rename_i block h
    obtain ⟨hc, hf, hP, hS⟩ := lookup_fields h
    rw [block.lower_eq, hc, hf, hP, hS]
  · exact levelsWith_eq _ _ _ _ _ _

private theorem levelsWith_parallel (P S : Bytes) (first c : Nat) (hp : P.length = N)
    (hc : c = CACHED) : levelsWith true P S first (2 ^ c) c = .inl (BlockTree.parallel P S first 5) := by
  subst hc
  unfold levelsWith
  rw [ite_eq_left ⟨rfl, hp, Nat.le_refl _, rfl⟩]
  rfl

/-- The overlapped schedule returns the same result and the same block as
searching first and selecting a block only on success. -/
theorem SigningBlock.prepare_eq (parallel : Bool) (previous : Option SigningBlock) (limit : Nat)
    (sk : SecretKey) (e : Nat) (search : Unit → ParallelSearch.Result) :
    prepare parallel previous limit sk e search =
      ((search ()).1.map (·, select parallel previous sk e), (search ()).2) := by
  unfold prepare select
  dsimp only
  rcases hl : lookup previous sk (min CACHED sk.b) (blockStart (min CACHED sk.b) e) with _ | block
  · dsimp only
    split
    · rename_i h
      obtain ⟨rfl, _, hp, _, _, hc⟩ := h
      simp only [BlockTree.parallelWith_eq, build, levelsWith_parallel _ _ _ _ hp hc]
    · rfl
  · rfl

attribute [local irreducible] keccak randomizerTries signatureWithPath levels

/-- Independent of the request history, including block changes, key changes and exhaustion. -/
theorem signCachedUsing_eq (parallel : Bool) (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) :
    (signCachedUsing parallel previous limit sk e m).1 = signTriesWith limit sk e m := by
  unfold signCachedUsing signTriesWith
  split
  · rfl
  · simp only [SigningBlock.prepare_eq, ParallelSearch.randomizerTriesUsing_eq]
    generalize randomizerTries sk.P sk.root e m _ limit 0 = result
    rcases result with ⟨_ | ⟨R, ds⟩, tries⟩
    · rfl
    · simp only [SigningBlock.select_lower, Option.map_some, path_full]

theorem signCached_eq (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) :
    (signCached previous limit sk e m).1 = signTriesWith limit sk e m :=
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
