module

public import Fast.Driver

/-! Experimental WOTS scheduling for the paired verification benchmark.
The production verifier keeps the three groups separate. -/

@[expose] public section

namespace leanXMSS.Fast.MixedRecover

open FastKeccak Recover

/-- Keep each starting digit in its own batches. -/
@[inline] def separate (header : Packed) (zero one two : List Input) : Groups Node :=
  ⟨run header 0 zero, run header 1 one, run header 2 two⟩

def prefixFour (header : Packed) (start stop : Nat) (xs : Four Input) : Four Node :=
  let ts := xs.map fun x ↦ withHeight header x.2
  Chain18.run ts (xs.map Prod.fst) start (stop - start)

/-- Finish up to three chains alongside the second group. Advance the
prefix to the second starting digit and retain its original addresses. -/
def joinChains (header : Packed) (start stop : Nat) (ys : List Input) :
    Nat → List Input → List Node × List Node
  | 1, a :: rest =>
    let v := chainNodesWith header a.2 a.1 (List.range' start (stop - start))
    let ends := run header stop ((v, a.2) :: ys)
    match ends with
    | x :: tail => (x :: run header start rest, tail)
    | _ => ([], [])
  | 2, a :: b :: rest =>
    let vs := prefixFour header start stop ⟨a, b, b, b⟩
    let ends := run header stop ((vs.a, a.2) :: (vs.b, b.2) :: ys)
    match ends with
    | x :: y :: tail => (x :: y :: run header start rest, tail)
    | _ => ([], [])
  | 3, a :: b :: c :: rest =>
    let vs := prefixFour header start stop ⟨a, b, c, c⟩
    let ends := run header stop ((vs.a, a.2) :: (vs.b, b.2) :: (vs.c, c.2) :: ys)
    match ends with
    | x :: y :: z :: tail => (x :: y :: z :: run header start rest, tail)
    | _ => ([], [])
  | _, xs => (run header start xs, run header stop ys)

def mixPrefix (header : Packed) (zero one two : List Input) (k : Nat) : Groups Node :=
  let l := one.length % 4
  if l ≠ 0 ∧ k + l ≤ 4 then
    let (a, b) := joinChains header 0 1 one k zero
    ⟨a, b, run header 2 two⟩
  else
    let r := two.length % 4
    if r ≠ 0 ∧ k + r ≤ 4 then
      let (a, c) := joinChains header 0 2 two k zero
      ⟨a, run header 1 one, c⟩
    else separate header zero one two

/-- Peel off a short final batch of three-step chains. Move a prefix
of that size instead of a suffix to avoid splitting the full batches. -/
@[inline] def mixed (header : Packed) (zero one two : List Input) : Groups Node :=
  let k := zero.length % 8
  if 0 < k ∧ k < 4 then mixPrefix header zero one two k
  else separate header zero one two

open Spec

/-- Feed the mixed schedule to the same compression and path code. -/
@[specialize] def recovered {α : Type} (pop : α → Node × α)
    (P : Bytes) (index : Nat) (data : α) (ds : List Nat) : VerifyCompression.Input × α :=
  let g := read pop V 0 ds data
  let ends := mixed (verifyHeader P CHAIN index) g.zero g.one g.two
  let s : VerifyCompression.Cursor := ⟨ds, ends.zero, ends.one, ends.two, g.done⟩
  let input := if P.length = N then VerifyCompression.blocks (verifyHeader P WOTS_PK index) s
    else .inr (compress P index s.ends)
  (input, g.path)

def verify (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) : Bool :=
  verifyBufferUsing recovered pk e m sig false (checkPrepared (Signature.pop sig) e)

end leanXMSS.Fast.MixedRecover
