module

public import Fast.Tree

@[expose] public section

namespace leanXMSS.Fast.SignChains

open FastKeccak

/-- A secret or endpoint paired with its original chain address. -/
abbrev Item := Node × Nat

variable (header : Packed) (stop : Nat → Nat)

def finish (start : Nat) (x : Item) : Item :=
  let steps := List.range' start (stop x.2 - start)
  (steps.foldl (chainStep (withHeight header x.2)) x.1, x.2)

def common (xs : Four Item) : Nat :=
  min (min (stop xs.a.2) (stop xs.b.2)) (min (stop xs.c.2) (stop xs.d.2))

def finish4 (start : Nat) (xs : Four Item) (ys : Four Node) : Four Item :=
  xs.zipWith (fun x y ↦ finish header stop start (y, x.2)) ys

def batch4 (xs : Four Item) : Four Item :=
  let n := common stop xs
  let ts := xs.map fun x ↦ withHeight header x.2
  finish4 header stop n xs (Chain20.run ts (xs.map Prod.fst) 0 n)

def batch8 (xs : Eight Item) : Eight Item :=
  let n := min (common stop xs.lo) (common stop xs.hi)
  let ts := xs.map fun x ↦ withHeight header x.2
  let ys := Chain8.run ts (xs.map Prod.fst) 0 n
  ⟨finish4 header stop n xs.lo ys.lo, finish4 header stop n xs.hi ys.hi⟩

def batches : List Item → List Item
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := batch8 header stop ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    ys.lo.a :: ys.lo.b :: ys.lo.c :: ys.lo.d ::
      ys.hi.a :: ys.hi.b :: ys.hi.c :: ys.hi.d :: batches rest
  | rest => mapInFours (finish header stop 0) (batch4 header stop) rest

/-- Group similar lengths so most steps fit in the shared prefix. Restore
signature order by chain index, independent of ties and batch width. -/
def run (values : List Node) : List Node :=
  let sorted := values.zipIdx.mergeSort fun x y ↦ stop x.2 ≤ stop y.2
  let ends := if Chain8.eightChains then batches header stop sorted
    else mapInFours (finish header stop 0) (batch4 header stop) sorted
  (ends.mergeSort fun x y ↦ x.2 ≤ y.2).map Prod.fst

end leanXMSS.Fast.SignChains
