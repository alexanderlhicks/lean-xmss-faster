module

public import Fast.Tree
public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace leanXMSS.Fast.Chains3

open FastKeccak

/-- Each XMSS WOTS chain has exactly three steps. Keeping the calls together
lets the compiler forward the digest words directly into the next input. -/
@[inline] def four (ts : Four Packed) (xs : Four Node) : Four Node :=
  let a := Chain18.nextState ts xs 0
  let b := Chain18.nextState ts (Chain18.digests a) 1
  Chain18.digests (Chain18.nextState ts (Chain18.digests b) 2)

-- Keep the portable round body small. The native builder raises
-- compiler.small on AVX-512 so both groups inline into recoverTransition.
def roundPair (w : Eight.Wide) (a b : UInt64) : Eight.Wide :=
  Eight.round8 (Eight.round8 w a) b

set_option maxRecDepth 32768 in
def group (w : Eight.Wide) (a b c d e f g h : UInt64) : Eight.Wide :=
  roundPair (roundPair (roundPair (roundPair w a b) c d) e f) g h

/-- The eight address words are constant across the remaining steps. -/
structure Addresses where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64

@[inline] def recoveryInputs (header : Packed) (words : Addresses) (xs : Eight Node) (i : Nat) :
    Eight.Wide :=
  let lo : Four Packed :=
    ⟨{ header with a04 := words.a }, { header with a04 := words.b },
     { header with a04 := words.c }, { header with a04 := words.d }⟩
  let hi : Four Packed :=
    ⟨{ header with a04 := words.e }, { header with a04 := words.f },
     { header with a04 := words.g }, { header with a04 := words.h }⟩
  Eight.interleave ⟨Chain8.blocks lo xs.lo i, Chain8.blocks hi xs.hi i⟩

set_option maxRecDepth 65536 in
/-- Finish one permutation, rebuild the padded blocks from its 18-byte
digests, then start the next permutation. The address words are fixed
for the whole chain, including both boundaries of a three-step chain. -/
@[noinline] def recoverTransition (header : Packed) (words : Addresses) (i : Nat)
    (w : Eight.Wide) : Eight.Wide :=
  let digests := Chain8.digests (Eight.lastEight group w)
  Eight.firstEight group (recoveryInputs header words digests i)

@[inline] def addresses (indices : Eight Nat) : Addresses :=
  ⟨heightLane indices.lo.a, heightLane indices.lo.b,
   heightLane indices.lo.c, heightLane indices.lo.d,
   heightLane indices.hi.a, heightLane indices.hi.b,
   heightLane indices.hi.c, heightLane indices.hi.d⟩

@[inline] def consecutive (j : Nat) : Eight Nat :=
  ⟨⟨j, j + 1, j + 2, j + 3⟩, ⟨j + 4, j + 5, j + 6, j + 7⟩⟩

/-- Single-step helpers for callers with consecutive indices. -/
@[inline] def inputs (header : Packed) (j : Nat) (xs : Eight Node) (i : Nat) : Eight.Wide :=
  recoveryInputs header (addresses (consecutive j)) xs i

@[inline] def transition (header : Packed) (j i : Nat) (w : Eight.Wide) : Eight.Wide :=
  recoverTransition header (addresses (consecutive j)) i w

/-- The starting digit determines which step boundaries remain. Verification
groups equal digits but keeps the original chain indices in every lane. -/
@[inline] def runPacked (header : Packed) (words : Addresses) (xs : Eight Node)
    (start : Nat) : Eight Node :=
  if start < 3 then
    let w := Eight.firstEight Eight.eightRounds (recoveryInputs header words xs start)
    let w := if start = 0 then recoverTransition header words 1 (Eight.middleEight w) else w
    let w := if start < 2 then recoverTransition header words 2 (Eight.middleEight w) else w
    Chain8.digests (Eight.lastEight Eight.eightRounds (Eight.middleEight w))
  else xs

@[inline] def runEight (header : Packed) (indices : Eight Nat) (xs : Eight Node)
    (start : Nat) : Eight Node :=
  runPacked header (addresses indices) xs start

/-- All leaves use the same nine groups of eight chain indices. Keep each
group's address words as a closed value, shared across leaves and trees. -/
@[noinline] def consecutiveAddresses (j : Nat) : Addresses :=
  match j with
  | 0 => addresses (consecutive 0)
  | 8 => addresses (consecutive 8)
  | 16 => addresses (consecutive 16)
  | 24 => addresses (consecutive 24)
  | 32 => addresses (consecutive 32)
  | 40 => addresses (consecutive 40)
  | 48 => addresses (consecutive 48)
  | 56 => addresses (consecutive 56)
  | 64 => addresses (consecutive 64)
  | _ => addresses (consecutive j)

/-- Use the same packed addresses and step boundaries for the consecutive
chain indices in key generation as for the selected indices in recovery. -/
@[inline] def eight (header : Packed) (j : Nat) (xs : Eight Node) : Eight Node :=
  runPacked header (consecutiveAddresses j) xs 0

/-- The compiler sees one common header and eight chain indices. Pack
the final digests in each branch so no intermediate node array escapes. -/
def endpoints (header : Packed) (j : Nat) (lo hi : Four Node) : Packed :=
  if Chain8.eightChains then
    Leaf8.packEndpoints (eight header j ⟨lo, hi⟩)
  else
    let t := withHeight header
    let left := Chain8.templates t j
    let right := Chain8.templates t (j + 4)
    Leaf8.packEndpoints ⟨four left lo, four right hi⟩

def recover (header : Packed) (start : Nat) (xs : Eight (Node × Nat)) : Eight Node :=
  runEight header (xs.map Prod.snd) (xs.map Prod.fst) start

end leanXMSS.Fast.Chains3
