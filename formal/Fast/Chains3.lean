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

@[inline] def eight (ts : Eight Packed) (xs : Eight Node) : Eight Node :=
  let t := Eight.interleave ts
  let a := Chain8.nextState t xs 0
  let b := Chain8.nextState t (Chain8.digests a) 1
  Chain8.digests (Chain8.nextState t (Chain8.digests b) 2)

/-- The compiler sees one common header and eight chain indices. Pack
the final digests in each branch so no intermediate node array escapes. -/
def endpoints (header : Packed) (j : Nat) (lo hi : Four Node) : Packed :=
  let t := withHeight header
  let left := Chain8.templates t j
  let right := Chain8.templates t (j + 4)
  if Chain8.eightChains then
    Leaf8.packEndpoints (eight ⟨left, right⟩ ⟨lo, hi⟩)
  else
    Leaf8.packEndpoints ⟨four left lo, four right hi⟩

end leanXMSS.Fast.Chains3
