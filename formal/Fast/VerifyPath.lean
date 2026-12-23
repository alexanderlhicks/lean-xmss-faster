module

public import Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- The current index is the leaf index divided by 2^z. Its low bit selects
the child side. Pass the parent index to the next level. -/
def climbFrom (header : Packed) : Nat → Nat → Node → List Node → Node
  | _, _, value, [] => value
  | z, index, value, sibling :: rest =>
    let parent := index / 2
    let next := if index % 2 = 0 then parentHash header (z + 1) parent value sibling
                else parentHash header (z + 1) parent sibling value
    climbFrom header (z + 1) parent next rest

def climbNodes (header : Packed) (e : Nat) (value : Node) (path : List Node) : Node :=
  climbFrom header 0 e value path

end leanXMSS.Fast
