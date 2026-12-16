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
  lower : List (List Bytes)
  valid : lower = levels P S first (2 ^ CACHED) CACHED

def SigningBlock.build (sk : SecretKey) (first : Nat) : SigningBlock :=
  ⟨sk.P, sk.S, first, levels sk.P sk.S first (2 ^ CACHED) CACHED, rfl⟩

def SigningBlock.select (previous : Option SigningBlock) (sk : SecretKey) (e : Nat) :
    SigningBlock :=
  let first := blockStart CACHED e
  match previous with
  | none => build sk first
  | some block =>
    if block.first = first ∧ block.P = sk.P ∧ block.S = sk.S then block
    else build sk first

/-- A successful search refreshes the single retained block. The PRF, root and upper
siblings always come from the current request. The caller still manages leaf indices. -/
def signCached (previous : Option SigningBlock) (limit : Nat) (sk : SecretKey)
    (e : Nat) (m : Bytes) : (Option Bytes × Nat) × Option SigningBlock :=
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then ((none, 0), previous)
  else
    let base := toNat ((keccak (Gen.prfInput sk e m)).take N)
    let (found, tries) := randomizerTries sk.P sk.root e m base limit 0
    match found with
    | none => ((none, tries), previous)
    | some (R, ds) =>
      let block := SigningBlock.select previous sk e
      let siblings := pathFrom CACHED H sk e block.lower
      ((some (signatureWithPath sk e R ds siblings), tries), some block)

end leanXMSS.Fast
