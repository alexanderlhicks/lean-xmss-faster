module

public import Fast.Recover

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- Decode one complete signature node and keep the unread suffix. A short
input follows the general reader's zero-fill convention. -/
def popNode : Bytes → Node × Bytes
  | a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: n :: o :: p :: q :: r :: rest =>
    let lo := a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
      (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)
    let mid := i.toUInt64 ||| (j.toUInt64 <<< 8) ||| (k.toUInt64 <<< 16) ||| (l.toUInt64 <<< 24) |||
      (m.toUInt64 <<< 32) ||| (n.toUInt64 <<< 40) ||| (o.toUInt64 <<< 48) ||| (p.toUInt64 <<< 56)
    (⟨lo, mid, (q.toUInt64 ||| (r.toUInt64 <<< 8)).toUInt16⟩, rest)
  | data => (readChainValue data, data.drop N)

def popNodes : Nat → Bytes → List Node × Bytes
  | 0, data => ([], data)
  | n + 1, data =>
    let (v, rest) := popNode data
    let (vs, path) := popNodes n rest
    (v :: vs, path)

/-- The authentication path begins exactly where the last WOTS value ends. -/
def endpointsAndPath (P : Bytes) (leaf : Nat) (data : Bytes) (ds : List Nat) : List Node × Bytes :=
  let (values, path) := popNodes V data
  (Recover.endpoints (chainHeader P leaf) ds values, path)

/-- Indexed step for comparison with the list-based fold. -/
def climbStep (header : Packed) (e : Nat) (node : Node) (entry : Node × Nat) : Node :=
  let (other, z) := entry
  let index := e / 2 ^ (z + 1)
  if e / 2 ^ z % 2 = 0 then parentHash header (z + 1) index node other
  else parentHash header (z + 1) index other node

/-- Consume siblings bottom up. The current index selects the child side.
Its quotient by two is both the parent address and the next index. -/
def climbLoop (header : Packed) : Nat → Nat → Nat → Node → Bytes → Node
  | 0, _, _, value, _ => value
  | n + 1, z, index, value, path =>
    let (sibling, rest) := popNode path
    let parent := index / 2
    let next := if index % 2 = 0 then parentHash header (z + 1) parent value sibling
      else parentHash header (z + 1) parent sibling value
    climbLoop header n (z + 1) parent next rest

def climb (P : Bytes) (value : Node) (e : Nat) (path : Bytes) : Bytes :=
  let header := singleInit (treePrefix P).toArray
  writeNode (climbLoop header H 0 e value path)

end leanXMSS.Fast
