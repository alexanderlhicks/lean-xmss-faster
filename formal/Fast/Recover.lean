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
def collect (ds : Array Nat) : List Input → Groups Input
  | [] => ⟨[], [], []⟩
  | x :: xs =>
    let g := collect ds xs
    match ds[x.2]?.getD 0 with
    | 0 => { g with zero := x :: g.zero }
    | 1 => { g with one := x :: g.one }
    | 2 => { g with two := x :: g.two }
    | _ => g

def restore (ds : Array Nat) : List Input → Groups Node → List Node
  | [], _ => []
  | x :: xs, g =>
    match ds[x.2]?.getD 0 with
    | 0 =>
      match g.zero with
      | y :: ys => y :: restore ds xs { g with zero := ys }
      | [] => []
    | 1 =>
      match g.one with
      | y :: ys => y :: restore ds xs { g with one := ys }
      | [] => []
    | 2 =>
      match g.two with
      | y :: ys => y :: restore ds xs { g with two := ys }
      | [] => []
    | _ => x.1 :: restore ds xs g

def single (header : Packed) (start : Nat) (x : Input) : Node :=
  chainNodesWith header x.2 x.1 (List.range' start (3 - start))

def four (header : Packed) (start : Nat) (xs : Four Input) : Four Node :=
  let ts := xs.map fun x ↦ withHeight header x.2
  Chain18.run ts (xs.map Prod.fst) start (3 - start)

def eight (header : Packed) (start : Nat) (xs : Eight Input) : Eight Node :=
  let ts := xs.map fun x ↦ withHeight header x.2
  Chain8.run ts (xs.map Prod.fst) start (3 - start)

def batches (header : Packed) (start : Nat) : List Input → List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := eight header start ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (batches header start rest))
  | rest => mapInFours (single header start) (four header start) rest

def run (header : Packed) (start : Nat) (xs : List Input) : List Node :=
  if Chain8.eightChains then batches header start xs
  else mapInFours (single header start) (four header start) xs

def endpoints (header : Packed) (ds : List Nat) (values : List Node) : List Node :=
  let digits := ds.toArray
  let xs := values.zipIdx
  let g := collect digits xs
  restore digits xs ⟨run header 0 g.zero, run header 1 g.one, run header 2 g.two⟩

end leanXMSS.Fast.Recover
