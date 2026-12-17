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

@[inline] def inputs (header : Packed) (j : Nat) (xs : Eight Node) (i : Nat) : Eight.Wide :=
  let t := withHeight header
  Eight.interleave ⟨Chain8.blocks (Chain8.templates t j) xs.lo i,
    Chain8.blocks (Chain8.templates t (j + 4)) xs.hi i⟩

-- Keep the portable round body small. The native builder raises
-- compiler.small on AVX-512 so both groups inline into transition.
def roundPair (w : Eight.Wide) (a b : UInt64) : Eight.Wide :=
  Eight.round8 (Eight.round8 w a) b

set_option maxRecDepth 32768 in
def group (w : Eight.Wide) (a b c d e f g h : UInt64) : Eight.Wide :=
  roundPair (roundPair (roundPair (roundPair w a b) c d) e f) g h

set_option maxRecDepth 65536 in
/-- Finish one permutation, rebuild the padded blocks from its 18-byte
digests, then start the next permutation. The two transitions share this
body. Only the states after rounds 16 and 8 cross the call boundary. -/
@[noinline] def transition (header : Packed) (j i : Nat) (w : Eight.Wide) : Eight.Wide :=
  let digests := Chain8.digests (Eight.lastEight group w)
  Eight.firstEight group (inputs header j digests i)

@[inline] def eight (header : Packed) (j : Nat) (xs : Eight Node) : Eight Node :=
  let w := Eight.firstEight Eight.eightRounds (inputs header j xs 0)
  let w := transition header j 1 (Eight.middleEight w)
  let w := transition header j 2 (Eight.middleEight w)
  Chain8.digests (Eight.lastEight Eight.eightRounds (Eight.middleEight w))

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

end leanXMSS.Fast.Chains3
