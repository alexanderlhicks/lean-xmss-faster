module

public import Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec

/-- Only the lower tree depends on the block. The equality is erased at runtime. -/
structure SigningBlock where
  P : Bytes
  S : Bytes
  first : Nat
  lower : TreeLevels
  parallel : Bool
  valid : lower = levelsWith parallel P S first (2 ^ CACHED) CACHED

def SigningBlock.build (parallel : Bool) (sk : SecretKey) (first : Nat) : SigningBlock :=
  ⟨sk.P, sk.S, first, levelsWith parallel sk.P sk.S first (2 ^ CACHED) CACHED, parallel, rfl⟩

def SigningBlock.lookup (previous : Option SigningBlock) (sk : SecretKey) (first : Nat) :
    Option SigningBlock :=
  match previous with
  | none => none
  | some block =>
    if block.first = first ∧ block.P = sk.P ∧ block.S = sk.S then some block else none

def SigningBlock.select (parallel : Bool) (previous : Option SigningBlock) (sk : SecretKey) (e : Nat) :
    SigningBlock :=
  let first := blockStart CACHED e
  match lookup previous sk first with
  | some block => block
  | none => build parallel sk first

/-- Only speculate on a cache miss with the full signing budget and ordinary
key lengths. Smaller budgets can exhaust before any tree work is needed. -/
def SigningBlock.prepare (parallel : Bool) (previous : Option SigningBlock) (limit : Nat)
    (sk : SecretKey) (e : Nat) (search : Unit → ParallelSearch.Result) :
    Option ((Bytes × List Nat) × SigningBlock) × Nat :=
  let first := blockStart CACHED e
  match lookup previous sk first with
  | some block =>
    let result := search ()
    (result.1.map (·, block), result.2)
  | none =>
    if h : parallel ∧ limit = ATTEMPTS ∧ sk.P.length = N ∧ sk.S.length = 32 ∧ sk.root.length = N then
      let pair := BlockTree.parallelWith sk.P sk.S first 5 search
      let block : SigningBlock := ⟨sk.P, sk.S, first, .inl pair.2, true, by
        unfold levelsWith
        rw [ite_eq_left ⟨rfl, h.2.2.1, Nat.le_refl _, rfl⟩]
        rfl⟩
      (pair.1.1.map (·, block), pair.1.2)
    else
      let result := search ()
      (result.1.map (·, build parallel sk first), result.2)

/-- A successful search refreshes the single retained block. The PRF, root and upper
siblings always come from the current request. The caller still manages leaf indices. -/
def signCachedUsing (parallel : Bool) (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) : (Option Bytes × Nat) × Option SigningBlock :=
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then ((none, 0), previous)
  else
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (found, tries) := SigningBlock.prepare parallel previous limit sk e
      (fun _ ↦ randomizerTriesUsing parallel sk.P sk.root e m base limit 0)
    match found with
    | none => ((none, tries), previous)
    | some ((R, ds), block) =>
      let siblings := pathFrom CACHED H sk e block.lower
      ((some (signatureWithPath sk e R ds siblings), tries), some block)

abbrev signCached := signCachedUsing false

end leanXMSS.Fast
