module

public import Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec

/-- Only the lower tree, of height `c = min CACHED b`, depends on the block. The equality is
erased at runtime. -/
structure SigningBlock where
  P : Bytes
  S : Bytes
  c : Nat
  first : Nat
  lower : TreeLevels
  parallel : Bool
  valid : lower = levelsWith parallel P S first (2 ^ c) c

def SigningBlock.build (parallel : Bool) (sk : SecretKey) (c first : Nat) : SigningBlock :=
  ⟨sk.P, sk.S, c, first, levelsWith parallel sk.P sk.S first (2 ^ c) c, parallel, rfl⟩

def SigningBlock.lookup (previous : Option SigningBlock) (sk : SecretKey) (c first : Nat) :
    Option SigningBlock :=
  match previous with
  | none => none
  | some block =>
    if block.c = c ∧ block.first = first ∧ block.P = sk.P ∧ block.S = sk.S then some block else none

/-- Only speculate on a cache miss with the full signing budget and ordinary
key lengths. Smaller budgets can exhaust before any tree work is needed. -/
def SigningBlock.prepare (parallel : Bool) (previous : Option SigningBlock) (limit : Nat)
    (sk : SecretKey) (e : Nat) (search : Unit → ParallelSearch.Result) :
    Option ((Bytes × List Nat) × SigningBlock) × Nat :=
  let c := min CACHED sk.b
  let first := blockStart c e
  match lookup previous sk c first with
  | some block =>
    let result := search ()
    (result.1.map (·, block), result.2)
  | none =>
    if h : parallel ∧ limit = ATTEMPTS ∧ sk.P.length = N ∧ sk.S.length = 32 ∧ sk.root.length = N ∧
        c = CACHED then
      let pair := BlockTree.parallelWith sk.P sk.S first 5 search
      let block : SigningBlock := ⟨sk.P, sk.S, c, first, .inl pair.2, true, by
        rw [h.2.2.2.2.2]
        unfold levelsWith
        rw [ite_eq_left ⟨rfl, h.2.2.1, Nat.le_refl _, rfl⟩]
        rfl⟩
      (pair.1.1.map (·, block), pair.1.2)
    else
      let result := search ()
      (result.1.map (·, build parallel sk c first), result.2)

/-- A successful search refreshes the single retained block. The PRF, root and upper
siblings always come from the current request. The caller still manages leaf indices. -/
def signCachedUsing (parallel : Bool) (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) : (Option Bytes × Nat) × Option SigningBlock :=
  if m.length ≠ MSG_LEN ∨ 2 ^ sk.b ≤ e then ((none, 0), previous)
  else
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (found, tries) := SigningBlock.prepare parallel previous limit sk e
      (fun _ ↦ randomizerTriesUsing parallel sk.P sk.root e m base limit 0)
    match found with
    | none => ((none, tries), previous)
    | some ((R, ds), block) =>
      let siblings := pathFrom (min CACHED sk.b) sk e block.lower
      ((some (signatureWithPath sk e R ds siblings), tries), some block)

abbrev signCached := signCachedUsing false

end leanXMSS.Fast
