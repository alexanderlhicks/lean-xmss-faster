module

public import Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- Climb from the leaf through the authentication path. The index of the parent at level
`z + 1` is `e / 2^(z + 1)`; the bit `z` of `e` selects the child side. -/
def climbNodes (header : Packed) (e : Nat) (value : Node) (path : List Node) : Node :=
  path.zipIdx.foldl (fun node (sibling, z) ↦
    let index := e / 2 ^ (z + 1)
    if e / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node sibling
    else parentHash header (z + 1) index sibling node) value

end leanXMSS.Fast
