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

def SigningBlock.select (parallel : Bool) (previous : Option SigningBlock) (sk : SecretKey) (e : Nat) :
    SigningBlock :=
  let first := blockStart CACHED e
  match previous with
  | none => build parallel sk first
  | some block =>
    if block.first = first ∧ block.P = sk.P ∧ block.S = sk.S then block
    else build parallel sk first

/-- A successful search refreshes the single retained block. The PRF, root and upper
siblings always come from the current request. The caller still manages leaf indices. -/
def signCachedUsing (parallel : Bool) (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) : (Option Bytes × Nat) × Option SigningBlock :=
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then ((none, 0), previous)
  else
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (found, tries) := randomizerTriesUsing parallel sk.P sk.root e m base limit 0
    match found with
    | none => ((none, tries), previous)
    | some (R, ds) =>
      let block := SigningBlock.select parallel previous sk e
      let siblings := pathFrom CACHED H sk e block.lower
      ((some (signatureWithPath sk e R ds siblings), tries), some block)

abbrev signCached := signCachedUsing false

end leanXMSS.Fast
