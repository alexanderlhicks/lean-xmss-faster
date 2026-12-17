module

public import Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

structure Verification where
  pk : Bytes
  index : Nat
  message : Bytes
  signature : ByteArray

def Verification.verify (x : Verification) : Bool :=
  verifyBuffer x.pk x.index x.message x.signature

namespace BatchVerify

structure Path where
  header : Packed
  expected : Bytes
  signature : ByteArray
  index : Nat
  offset : Nat
  leaf : VerifyCompression.Input

def prepare (x : Verification) : Option Path :=
  verifyBufferWith x.pk x.index x.message x.signature none fun root P ends offset ↦
    some ⟨singleInit (treePrefix P).toArray, root, x.signature, x.index, offset,
      VerifyCompression.prepare P x.index ends⟩

def finish (x : Path) : Bool :=
  let v := VerifyCompression.digest x.leaf
  writeNode (climbLoop (Signature.pop x.signature) x.header H 0 x.index v x.offset) == x.expected

/-- Each lane has its own public seed, address, child order and sibling. -/
def block (z : Nat) (x : Path) (v : Node) : Packed :=
  let index := x.index >>> z
  let sibling := Signature.node x.signature (x.offset + z * N)
  let header := withHeight x.header (z + 1)
  if index % 2 = 0 then parentBlock header (index / 2) v sibling
  else parentBlock header (index / 2) sibling v

def loop (xs : Eight Path) : Nat → Nat → Eight Node → Eight Node
  | 0, _, vs => vs
  | n + 1, z, vs => loop xs n (z + 1) (Tree8.hash (xs.zipWith (block z) vs))

def finish8 (xs : Eight Path) : Eight Bool :=
  let vs := VerifyCompression.digest8 (xs.map Path.leaf)
  xs.zipWith (fun x v ↦ writeNode v == x.expected) (loop xs H 0 vs)

/-- If any lane failed early, reuse the recovered leaves in the other lanes. -/
def batch (xs : Eight (Option Path)) : Eight Bool :=
  match xs with
  | ⟨⟨some a, some b, some c, some d⟩, ⟨some e, some f, some g, some h⟩⟩ =>
    finish8 ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  | rest => rest.map (·.any finish)

def run : List Verification → List Bool → List Bool
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, acc =>
    let xs : Eight Verification := ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    let ys := batch (xs.map prepare)
    run rest (ys.hi.d :: ys.hi.c :: ys.hi.b :: ys.hi.a ::
      ys.lo.d :: ys.lo.c :: ys.lo.b :: ys.lo.a :: acc)
  | rest, acc => List.reverseAux acc (rest.map Verification.verify)

end BatchVerify

/-- Verify independent signatures in input order. Groups of eight share WOTS
compression and authentication path permutations. A short tail uses individual checks. -/
def verifyMany (xs : List Verification) : List Bool := BatchVerify.run xs []

end leanXMSS.Fast
