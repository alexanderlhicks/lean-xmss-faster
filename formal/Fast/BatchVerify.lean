module

public import Fast.Driver

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- One verification request; the signature carries its leaf index. -/
structure Verification where
  pk : Bytes
  message : Bytes
  signature : ByteArray

def Verification.verify (x : Verification) : Bool :=
  verifyBuffer x.pk x.message x.signature

namespace Batch

def prepare (x : Verification) : Option PendingPath :=
  prepareWith x.pk x.message (decide (x.signature.size = SIG))
    (Signature.slice x.signature) (fun _ ↦ Signature.bufferBody x.signature)

/-- The lane's own header, current index and sibling determine its parent block. -/
def block (z : Nat) (w : PendingPath) (v : Node) : Packed :=
  let template := withHeight w.header (z + 1)
  let sibling := w.path.headD ⟨0, 0, 0⟩
  let i := w.index / 2
  if w.index % 2 = 0 then parentBlock template i v sibling
  else parentBlock template i sibling v

def advance (w : PendingPath) : PendingPath :=
  { w with index := w.index / 2, path := w.path.tail }

/-- Keep one signature per lane through all levels, even for unrelated public keys. -/
def climb : Nat → Nat → Eight PendingPath → Eight Node → Eight Node
  | 0, _, _, vs => vs
  | n + 1, z, ws, vs =>
    let next := hashEight (ws.zipWith (block z) vs)
    climb n (z + 1) (ws.map advance) next

def finish (ws : Eight PendingPath) : Eight Bool :=
  let tops := climb H 0 ws (ws.map PendingPath.leaf)
  ws.zipWith (fun w top ↦ writeNode top == w.root) tops

/-- If any signature was rejected early, finish the other paths individually.
Never repeat WOTS recovery or discard an independent result. -/
def close : Eight (Option PendingPath) → Eight Bool
  | ⟨⟨some a, some b, some c, some d⟩, ⟨some e, some f, some g, some h⟩⟩ =>
    finish ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  | ws => ws.map fun w ↦ w.elim false PendingPath.finish

/-- Accumulate in reverse order to keep stack use independent of batch size. -/
def groups : List Verification → List Bool → List Bool
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, acc =>
    let xs : Eight Verification := ⟨⟨a,b,c,d⟩, ⟨e,f,g,h⟩⟩
    let ys := close (xs.map prepare)
    groups rest (ys.hi.d :: ys.hi.c :: ys.hi.b :: ys.hi.a ::
      ys.lo.d :: ys.lo.c :: ys.lo.b :: ys.lo.a :: acc)
  | rest, acc => acc.reverseAux (rest.map Verification.verify)

end Batch

/-- Use eight independent paths on eight-lane builds. Short tails and
four-lane builds use the individual verifier. -/
def verifyMany (xs : List Verification) : List Bool :=
  if Chain8.eightChains then Batch.groups xs [] else xs.map Verification.verify

end leanXMSS.Fast
