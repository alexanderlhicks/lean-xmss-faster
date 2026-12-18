module

public import Fast.Wots

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak

/-- Eight WOTS leaves. Each leaf advances its chains eight at a time through
`wotsPkNode`; packing SHAKE and compression across leaves awaits a 42-byte
header layout. -/
def run8 (P S : Bytes) (leaves : Eight Nat) : Eight Node :=
  leaves.map (wotsPkNode P S)

/-- Preserve the actual leaf indices, including the offset of a parallel chunk. -/
def generate8 (P S : Bytes) : List Nat → List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := run8 P S ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (generate8 P S rest))
  | rest => rest.map (wotsPkNode P S)

def generate (P S : Bytes) (first count : Nat) : List Node :=
  generate8 P S (List.range' first count)

end leanXMSS.Fast.LeafBatch
