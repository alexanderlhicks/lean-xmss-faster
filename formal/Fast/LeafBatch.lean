module

public import Fast.Wots
public import HashSigTools.Fast.Leaf8

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

abbrev Words := List UInt64

/-- Squeeze four independent SHAKE streams, retaining their leaf order. -/
def squeeze : Nat → Four Packed → Four Words
  | 0, states => states.map fun s ↦ ShakeChains.prependLanes s []
  | n + 1, states => Four.zipWith ShakeChains.prependLanes states (squeeze n (permute4 states))

def lanes (inputs : Four Bytes) (groups : Nat) : Four Words :=
  if shortInputs inputs then
    squeeze ((groups * 72 - 1) / Keccak.rate) (permute4 (inputs.map shakeBlock))
  else inputs.map fun data ↦ ShakeChains.lanes data groups

/-- Pop a complete rate block or the padded 14-lane tail of an XMSS WOTS key.
A different width falls back to the general packed sponge. -/
def popBlock : Bool → Words → Option (Packed × Words)
  | false, w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: w9 :: w10 ::
      w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest =>
    some (⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12,
      w13, w14, w15, w16, 0, 0, 0, 0, 0, 0, 0, 0⟩, rest)
  | true, [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13] =>
    some (⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, 1, 0,
      0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩, [])
  | _, _ => none

/-- Once a stream ends early, finish each sponge from its current state. -/
def absorb : Nat → Four Packed → Four Words → Four Packed
  | n, states, ws =>
    let blocks := ws.map (popBlock (n == 0))
    match blocks.a, blocks.b, blocks.c, blocks.d with
    | some a, some b, some c, some d =>
      let next := permute4 (Four.zipWith xorRate states ⟨a.1, b.1, c.1, d.1⟩)
      match n with
      | 0 => next
      | k + 1 => absorb k next ⟨a.2, b.2, c.2, d.2⟩
    | _, _, _, _ => Four.zipWith Compression.absorbWords states ws

/-- Each pair of four-node groups contributes 18 lanes to the compressor. -/
def leafWords (P : Bytes) (leaf : Nat) (ws : Words) : Words :=
  let ends := Chain8.endpointWords (withHeight (chainHeader P leaf)) (W - 1) (V / 4) ws
  Compression.prefixWords 5 (P ++ adrs WOTS_PK leaf) ends

/-- Five header lanes and 162 endpoint lanes occupy nine complete blocks
and 14 lanes of a tenth. -/
def compress4 (ws : Four Words) : Four Node :=
  let zero := pack (Vector.replicate 25 0)
  (absorb 9 ⟨zero, zero, zero, zero⟩ ws).map digestNode

/-- Across leaves for SHAKE and compression, within a leaf for the chains. -/
def run (P S : Bytes) (leaves : Four Nat) : Four Node :=
  if P.length = N then
    let inputs := leaves.map fun leaf ↦ P ++ adrs WOTS_PRF leaf ++ S
    compress4 (Four.zipWith (leafWords P) leaves (lanes inputs (V / 4)))
  else leaves.map (wotsPkNode P S)

/-- Five header lanes and nine groups of 18 endpoint lanes occupy nine
full blocks and 14 lanes of the padded final block. -/
def compressionBlocksWith (header : Packed) (a b c d e f g h i : Packed) : Blocks 9 :=
  prependPacked (n := 5) header a b c d
   (⟨d.a09, d.a10, d.a11, d.a12, d.a13, d.a14, d.a15, d.a16, d.a17,
    e.a00, e.a01, e.a02, e.a03, e.a04, e.a05, e.a06, e.a07, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨e.a08, e.a09, e.a10, e.a11, e.a12, e.a13, e.a14, e.a15, e.a16,
    e.a17, f.a00, f.a01, f.a02, f.a03, f.a04, f.a05, f.a06, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨f.a07, f.a08, f.a09, f.a10, f.a11, f.a12, f.a13, f.a14, f.a15,
    f.a16, f.a17, g.a00, g.a01, g.a02, g.a03, g.a04, g.a05, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨g.a06, g.a07, g.a08, g.a09, g.a10, g.a11, g.a12, g.a13, g.a14,
    g.a15, g.a16, g.a17, h.a00, h.a01, h.a02, h.a03, h.a04, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨h.a05, h.a06, h.a07, h.a08, h.a09, h.a10, h.a11, h.a12, h.a13,
    h.a14, h.a15, h.a16, h.a17, i.a00, i.a01, i.a02, i.a03, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨i.a04, i.a05, i.a06, i.a07, i.a08, i.a09, i.a10, i.a11, i.a12,
    i.a13, i.a14, i.a15, i.a16, i.a17, 1, 0, 0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩)

def compressionBlocks (header : Bytes) (a b c d e f g h i : Packed) : Blocks 9 :=
  compressionBlocksWith (readHeader header) a b c d e f g h i

/-- Group i starts at lane i of block i. It takes 17 - i words from that
block and i + 1 from the next. Only the first 162 lanes are consumed. -/
@[inline] def leafBlocksUsing (endpoints : Nat → Four Node → Four Node → Packed)
    (pk : Packed) (states : Blocks 9) : Blocks 9 :=
  let (a, b, c, d, e, f, g, h, i, j) := states
  let (x0, x1, x2, x3) := first32With endpoints a b c d e
  let x4 := endpoints 32
    (ShakeChains.unpackFour e.a04 e.a05 e.a06 e.a07 e.a08 e.a09 e.a10 e.a11 e.a12)
    (ShakeChains.unpackFour e.a13 e.a14 e.a15 e.a16 f.a00 f.a01 f.a02 f.a03 f.a04)
  let x5 := endpoints 40
    (ShakeChains.unpackFour f.a05 f.a06 f.a07 f.a08 f.a09 f.a10 f.a11 f.a12 f.a13)
    (ShakeChains.unpackFour f.a14 f.a15 f.a16 g.a00 g.a01 g.a02 g.a03 g.a04 g.a05)
  let x6 := endpoints 48
    (ShakeChains.unpackFour g.a06 g.a07 g.a08 g.a09 g.a10 g.a11 g.a12 g.a13 g.a14)
    (ShakeChains.unpackFour g.a15 g.a16 h.a00 h.a01 h.a02 h.a03 h.a04 h.a05 h.a06)
  let x7 := endpoints 56
    (ShakeChains.unpackFour h.a07 h.a08 h.a09 h.a10 h.a11 h.a12 h.a13 h.a14 h.a15)
    (ShakeChains.unpackFour h.a16 i.a00 i.a01 i.a02 i.a03 i.a04 i.a05 i.a06 i.a07)
  let x8 := endpoints 64
    (ShakeChains.unpackFour i.a08 i.a09 i.a10 i.a11 i.a12 i.a13 i.a14 i.a15 i.a16)
    (ShakeChains.unpackFour j.a00 j.a01 j.a02 j.a03 j.a04 j.a05 j.a06 j.a07 j.a08)
  compressionBlocksWith pk x0 x1 x2 x3 x4 x5 x6 x7 x8

def leafBlocksWith (chain pk : Nat → Packed) (leaf : Nat) (states : Blocks 9) : Blocks 9 :=
  leafBlocksUsing (endpoints8 (withHeight (chain leaf)) (W - 1)) (pk leaf) states

def leafBlocks (P : Bytes) : Nat → Blocks 9 → Blocks 9 :=
  leafBlocksWith (chainHeader P) (fun i ↦ readHeader (P ++ adrs WOTS_PK i))

/-- All eight inputs must fit the first SHAKE block. Longer seeds retain
the general sponge path, and unusual public parameters use individual leaves. -/
def run8 (P S : Bytes) (leaves : Eight Nat) : Eight Node :=
  if P.length = N then
    let inputs := leaves.map fun leaf ↦ P ++ adrs WOTS_PRF leaf ++ S
    if shortInputs inputs.lo ∧ shortInputs inputs.hi then
      let states := squeeze8 9 (Eight.permute8 (inputs.map shakeBlock))
      compress8 (Eight.zipWith (leafBlocks P) leaves states)
    else ⟨run P S leaves.lo, run P S leaves.hi⟩
  else leaves.map (wotsPkNode P S)

/-- Keep the existing four-way and individual paths for short tails. -/
def generate8 (P S : Bytes) : List Nat → List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    let ys := run8 P S ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
    Chain8.prepend ys.lo (Chain8.prepend ys.hi (generate8 P S rest))
  | rest => mapInFours (wotsPkNode P S) (run P S) rest

def generate (P S : Bytes) (first count : Nat) : List Node :=
  generate8 P S (List.range' first count)

end leanXMSS.Fast.LeafBatch
