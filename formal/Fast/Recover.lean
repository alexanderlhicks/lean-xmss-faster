module

public import Fast.SignChains
public import HashSigTools.Fast.Chains

@[expose] public section

namespace leanXMSS.Fast.Recover

open FastKeccak SignChains

/-- Keep the lane choice outside the constructor so Lean can pass its
three fields straight to the next hash without boxing a node. -/
@[noinline] def mask (i start : Nat) : UInt64 :=
  if i ≤ start then ~~~0 else 0

/-- At step i, a chain starting at i or later still needs its signature value. -/
@[inline] def select (i : Nat) (x : Nat × Node) (v : Node) : Node :=
  let m := mask i x.1
  ⟨(x.2.lo &&& m) ||| (v.lo &&& ~~~m),
   (x.2.mid &&& m) ||| (v.mid &&& ~~~m),
   (x.2.hi &&& m) ||| (v.hi &&& ~~~m)⟩

/-- Keep the permutation output interleaved. The final selection also covers
a signature value that was already at the endpoint. -/
def loop (ts : Eight.Wide) (inputs : Eight (Nat × Node)) :
    Nat → Nat → Eight.Wide → Eight Node
  | i, 0, w => inputs.zipWith (select i) (Chain8.digests w)
  | i, n + 1, w =>
    let vs := inputs.zipWith (select i) (Chain8.digests w)
    loop ts inputs (i + 1) n (Chain8.nextState ts vs i)

@[inline] def earliest (s : Four (Nat × Node)) : Nat :=
  min (min s.a.1 s.b.1) (min s.c.1 s.d.1)

variable (header : Packed) (start : Nat → Nat) (stop : Nat)

def single (x : Item) : Item :=
  let steps := List.range' (start x.2) (stop - start x.2)
  (steps.foldl (chainStep (withHeight header x.2)) x.1, x.2)

def batch4 (xs : Four Item) : Four Item :=
  let chains := xs.map fun x ↦ Chain.mk x.2 (start x.2) x.1
  let ys := Chain.finish4 (withHeight header) chainStep Chain20.run stop chains
  xs.zipWith (fun x y ↦ (y, x.2)) ys

def batch8 (xs : Eight Item) : Eight Item :=
  let inputs := xs.map fun x ↦ (start x.2, x.1)
  let i := min stop (min (earliest inputs.lo) (earliest inputs.hi))
  let ts := Eight.interleave (xs.map fun x ↦ withHeight header x.2)
  -- Every lane selects its signature value at i, so the initial state is immaterial.
  let ys := loop ts inputs i (stop - i) ts
  xs.zipWith (fun x y ↦ (y, x.2)) ys

def batches : List Item → List Item
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := batch8 header start stop ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    ys.lo.a :: ys.lo.b :: ys.lo.c :: ys.lo.d ::
      ys.hi.a :: ys.hi.b :: ys.hi.c :: ys.hi.d :: batches rest
  | rest => mapInFours (single header start stop) (batch4 header start stop) rest

/-- The starting digits are nibbles. Clamp only the bucket index, keeping
the original start for the chain calculation even for larger inputs. -/
def group (xs : List Item) : List Item :=
  let buckets := xs.foldl (fun (bs : Array (List Item)) x ↦
    bs.modify (min (start x.2) 15) (x :: ·)) (Array.replicate 16 [])
  buckets.toList.flatten

/-- Each endpoint still carries its unique original index. -/
def scatter (out : Array Node) (ends : List Item) : Array Node :=
  ends.foldl (fun a x ↦ a.setIfInBounds x.2 x.1) out

def run (values : List Node) : List Node :=
  let ends := batches header start stop (group start values.zipIdx)
  (scatter values.toArray ends).toList

end leanXMSS.Fast.Recover
