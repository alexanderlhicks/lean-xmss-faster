module

public import Fast.Wots
public import Fast.Leaf8Layout
public import HashSigTools.Fast.LeafInput

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

/-- One leaf's compression input as lanes and a two-byte tail, given its chains `c` by chain
index: the list schedule that each lane of `leaf8Gen` unrolls. `hd` holds the header's first five
lanes and `carry` its last two bytes. -/
def leafWords (c : Nat → Node → Node) (hd : Packed) (carry : UInt64) (lanes : List UInt64) :
    List UInt64 × UInt64 :=
  let ends := ShakeChains.consume (fun j xs ↦ ⟨c j xs.a, c (j + 1) xs.b, c (j + 2) xs.c, c (j + 3) xs.d⟩)
    0 (V / 4) lanes
  let (ws, tail) := Compression.shift16 carry (Compression.pairWords ends)
  (hd.a00 :: hd.a01 :: hd.a02 :: hd.a03 :: hd.a04 :: ws, tail)

/-- The chain index of every lane. -/
@[inline] def withHeight8 (w : Eight.Wide) (j : Nat) : Eight.Wide :=
  let h := heightBits j
  { w with
    a04_0 := w.a04_0 ||| h, a04_1 := w.a04_1 ||| h, a04_2 := w.a04_2 ||| h, a04_3 := w.a04_3 ||| h,
    a04_4 := w.a04_4 ||| h, a04_5 := w.a04_5 ||| h, a04_6 := w.a04_6 ||| h, a04_7 := w.a04_7 ||| h }

set_option maxRecDepth 65536 in
/-- Eight leaves from interleaved chain and compression headers and first SHAKE blocks. -/
def leaf8With (tc hd : Eight.Wide) (carry : UInt64) (s0 : Eight.Wide) : Chain8.Nodes8 :=
  leaf8Gen Eight.permuteWide (fun j x ↦ Chain8.runNodes (withHeight8 tc j) x 0 (W - 1)) hd carry s0

/-- A tree's SHAKE input, chain header and compression header at leaf index 0. Each leaf ORs its
index into lanes 3 and 4. -/
structure Templates where
  prf : Packed
  chain : Packed
  pk : Packed
  carry : UInt64

def templates (P S : Bytes) : Templates :=
  ⟨shakeBlock (P ++ adrs WOTS_PRF 0 ++ S), chainHeader P 0, (popRate (P ++ adrs WOTS_PK 0)).1,
    Compression.headerCarry (P ++ adrs WOTS_PK 0)⟩

/-- Eight WOTS leaves, one per lane, from SHAKE to compression. -/
def run8With (ts : Templates) (leaves : Eight Nat) : Eight Node :=
  (leaf8With (Eight.interleave (leaves.map (withLeaf ts.chain)))
    (Eight.interleave (leaves.map (withLeaf ts.pk))) ts.carry
    (Eight.permuteWide (Eight.interleave (leaves.map (withLeaf ts.prf))))).unpack

/-- Seeds too long for one SHAKE block and unusual public parameters take the
leaf-by-leaf path. -/
def run8 (P S : Bytes) (leaves : Eight Nat) : Eight Node :=
  if P.length = N ∧ S.length < 94 then run8With (templates P S) leaves
  else leaves.map (wotsPkNode P S)

/-- Preserve the actual leaf indices, including the offset of a parallel chunk. -/
def generate8 (P S : Bytes) (xs : List Nat) : List Node :=
  if P.length = N ∧ S.length < 94 then
    mapBatches (run8With (templates P S)) (·.map (wotsPkNode P S)) xs
  else xs.map (wotsPkNode P S)

def generate (P S : Bytes) (first count : Nat) : List Node :=
  generate8 P S (List.range' first count)

end leanXMSS.Fast.LeafBatch
