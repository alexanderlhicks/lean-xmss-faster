module

public import Fast.Wots
public import Fast.Chains3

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
def collect : Nat → List Nat → (@& List Node) → Groups Input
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
def restoreWith : List Nat → List Node → List Node → List Node → List Node → List Node
  | _, [], _, _, _ => []
  | ds, v :: vs, zero, one, two =>
    match ds.headD 0 with
    | 0 =>
      match zero with
      | y :: ys => y :: restoreWith ds.tail vs ys one two
      | [] => []
    | 1 =>
      match one with
      | y :: ys => y :: restoreWith ds.tail vs zero ys two
      | [] => []
    | 2 =>
      match two with
      | y :: ys => y :: restoreWith ds.tail vs zero one ys
      | [] => []
    | _ => v :: restoreWith ds.tail vs zero one two

@[inline] def restore (ds : List Nat) (values : List Node) (g : Groups Node) : List Node :=
  restoreWith ds values g.zero g.one g.two

def single (header : Packed) (start : Nat) (x : Input) : Node :=
  chainNodesWith header x.2 x.1 (List.range' start (3 - start))

def four (header : Packed) (start : Nat) (xs : Four Input) : Four Node :=
  let ts := xs.map fun x ↦ withHeight header x.2
  Chain18.run ts (xs.map Prod.fst) start (3 - start)

@[inline] def eight (header : Packed) (start : Nat) (xs : Eight Input) : Eight Node :=
  Chains3.recover header start xs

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

/-- The three groups that still need hashes, the endpoints already present
in the signature and the cursor immediately following the last WOTS value. -/
structure Partition (α : Type) where
  zero : List Input
  one : List Input
  two : List Input
  done : List Node
  path : α

@[inline] def Partition.prepend {α : Type} (g : Partition α) (digit i : Nat) (v : Node) :
    Partition α :=
  match digit with
  | 0 => { g with zero := (v, i) :: g.zero }
  | 1 => { g with one := (v, i) :: g.one }
  | 2 => { g with two := (v, i) :: g.two }
  | _ => { g with done := v :: g.done }

/-- Classify a node immediately after reading it. Keep the chain address
for unfinished values and store each value in just one list. -/
@[specialize] def read {α : Type} (pop : α → Node × α) :
    Nat → Nat → List Nat → α → Partition α
  | 0, _, _, data => ⟨[], [], [], [], data⟩
  | n + 1, i, ds, data =>
    let (v, rest) := pop data
    let g := read pop n (i + 1) ds.tail rest
    g.prepend (ds.headD 0) i v

/-- Return endpoints in signature order. If the digits run out, all
remaining values have the default starting digit zero. -/
def merge : List Nat → List Node → List Node → List Node → List Node → List Node
  | [], zero, _, _, _ => zero
  | d :: ds, zero, one, two, done =>
    match d with
    | 0 =>
      match zero with
      | y :: ys => y :: merge ds ys one two done
      | [] => []
    | 1 =>
      match one with
      | y :: ys => y :: merge ds zero ys two done
      | [] => []
    | 2 =>
      match two with
      | y :: ys => y :: merge ds zero one ys done
      | [] => []
    | _ =>
      match done with
      | y :: ys => y :: merge ds zero one two ys
      | [] => []

@[specialize] def readEndpoints {α : Type} (pop : α → Node × α) (header : Packed)
    (n : Nat) (ds : List Nat) (data : α) : List Node × α :=
  let g := read pop n 0 ds data
  (merge ds (run header 0 g.zero) (run header 1 g.one) (run header 2 g.two) g.done, g.path)

end leanXMSS.Fast.Recover
