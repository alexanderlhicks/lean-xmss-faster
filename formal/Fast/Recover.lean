module

public import Fast.Wots
public import HashSigTools.Fast.Chain8

@[expose] public section

namespace leanXMSS.Fast.Recover

open FastKeccak

/-- Each starting value keeps its original chain address during grouping. -/
abbrev Input := Node × Nat

structure Groups (α : Type) where
  zero : List α
  one : List α
  two : List α

/-- Digit 3 is already at the endpoint. Only the other three digits need work. -/
def collect : Nat → List Nat → List Node → Groups Input
  | _, _, [] => ⟨[], [], []⟩
  | i, ds, v :: vs =>
    let g := collect (i + 1) ds.tail vs
    match ds.headD 0 with
    | 0 => { g with zero := (v, i) :: g.zero }
    | 1 => { g with one := (v, i) :: g.one }
    | 2 => { g with two := (v, i) :: g.two }
    | _ => g

/-- Consume the three result lists in digit order, reusing finished
signature nodes directly. Missing digits default to zero in both passes. -/
def restore : List Nat → List Node → Groups Node → List Node
  | _, [], _ => []
  | ds, v :: vs, g =>
    match ds.headD 0 with
    | 0 =>
      match g.zero with
      | y :: ys => y :: restore ds.tail vs { g with zero := ys }
      | [] => []
    | 1 =>
      match g.one with
      | y :: ys => y :: restore ds.tail vs { g with one := ys }
      | [] => []
    | 2 =>
      match g.two with
      | y :: ys => y :: restore ds.tail vs { g with two := ys }
      | [] => []
    | _ => v :: restore ds.tail vs g

def single (header : Packed) (start : Nat) (x : Input) : Node :=
  chainNodesWith header x.2 x.1 (List.range' start (3 - start))

def four (header : Packed) (start : Nat) (xs : Four Input) : Four Node :=
  let ts := xs.map fun x ↦ withHeight header x.2
  Chain18.run ts (xs.map Prod.fst) start (3 - start)

def eight (header : Packed) (start : Nat) (xs : Eight Input) : Eight Node :=
  let ts := xs.map fun x ↦ withHeight header x.2
  Chain8.run ts (xs.map Prod.fst) start (3 - start)

/-- Repeat the last input in unused lanes and return only real endpoints. -/
def fours (header : Packed) (start : Nat) : List Input → List Node
  | a :: b :: c :: d :: rest =>
    Chain8.prepend (four header start ⟨a, b, c, d⟩) (fours header start rest)
  | [a, b, c] =>
    let ys := four header start ⟨a, b, c, c⟩
    [ys.a, ys.b, ys.c]
  | [a, b] =>
    let ys := four header start ⟨a, b, b, b⟩
    [ys.a, ys.b]
  | [a] => [single header start a]
  | [] => []

def batches (header : Packed) (start : Nat) : List Input → List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := eight header start ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (batches header start rest))
  | [a, b, c, d, e, f, g] =>
    let ys := eight header start ⟨⟨a, b, c, d⟩, ⟨e, f, g, g⟩⟩
    Chain8.prepend ys.lo [ys.hi.a, ys.hi.b, ys.hi.c]
  | [a, b, c, d, e, f] =>
    let ys := eight header start ⟨⟨a, b, c, d⟩, ⟨e, f, f, f⟩⟩
    Chain8.prepend ys.lo [ys.hi.a, ys.hi.b]
  | [a, b, c, d, e] =>
    let ys := eight header start ⟨⟨a, b, c, d⟩, ⟨e, e, e, e⟩⟩
    Chain8.prepend ys.lo [ys.hi.a]
  | rest => fours header start rest

def run (header : Packed) (start : Nat) (xs : List Input) : List Node :=
  if Chain8.eightChains then batches header start xs
  else fours header start xs

def endpoints (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  let g := collect 0 ds values
  restore ds values ⟨run header 0 g.zero, run header 1 g.one, run header 2 g.two⟩

end leanXMSS.Fast.Recover
