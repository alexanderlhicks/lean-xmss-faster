module

public import HashSigTools.Fast.Four

@[expose] public section

namespace FastKeccak

/-- A partially evaluated hash chain. Its address stays with it during grouping. -/
structure Chain (α : Type) where
  index : Nat
  start : Nat
  value : α

namespace Chain

variable {α β : Type}

/-- Read results from the two partitions in the original order. -/
def restore (left : α → Bool) : List α → List β → List β → List β
  | [], _, _ => []
  | x :: xs, ys, zs =>
    if left x then
      match ys with
      | [] => []
      | y :: rest => y :: restore left xs rest zs
    else
      match zs with
      | [] => []
      | z :: rest => z :: restore left xs ys rest

/-- A small number of partitions brings similar starting steps together.
Correctness is independent of the grouping function. -/
def grouped (group : Nat → α → Bool) (run : List α → List β) : Nat → List α → List β
  | 0, xs => run xs
  | n + 1, xs =>
    let left := group n
    let (ys, zs) := xs.partition left
    restore left xs (grouped group run n ys) (grouped group run n zs)

variable (template : Nat → Packed) (step : Packed → α → Nat → α)
  (batch : Four Packed → Four α → List Nat → Four α)

@[inline] def advance (stop : Nat) (t : Packed) (x : Chain α) : α :=
  (List.range' x.start (stop - x.start)).foldl (step t) x.value

/-- Advance each chain to the last starting position, then perform every
remaining step on all four states at once. No chain goes past the endpoint. -/
def finish4 (stop : Nat) (xs : Four (Chain α)) : Four α :=
  let pivot := min stop (max (max xs.a.start xs.b.start) (max xs.c.start xs.d.start))
  let ts := xs.map fun x ↦ template x.index
  let values := ts.zipWith (advance step pivot) xs
  batch ts values (List.range' pivot (stop - pivot))

def finish (stop : Nat) (x : Chain α) : α :=
  advance step stop (template x.index) x

def recover (stop bits shift : Nat) (xs : List (Chain α)) : List α :=
  grouped (fun n x ↦ x.start.testBit (n + shift))
    (mapInFours (finish template step stop) (finish4 template step batch stop)) bits xs

end Chain
end FastKeccak
