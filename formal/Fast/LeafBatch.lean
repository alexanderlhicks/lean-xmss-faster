module

public import Fast.Wots

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak

abbrev Words := List UInt64

/-- Squeeze four independent SHAKE streams, retaining their leaf order. -/
def squeeze : Nat → Four Packed → Four Words
  | 0, states => states.map fun s ↦ ShakeChains.prependLanes s []
  | n + 1, states => Four.zipWith ShakeChains.prependLanes states (squeeze n (permute4 states))

def shakeBlock (data : Bytes) : Packed :=
  xorRate (pack (Vector.replicate 25 0)) (popRate (Keccak.padBlock Keccak.shakePadFirst data)).1

def lanes (inputs : Four Bytes) (groups : Nat) : Four Words :=
  if inputs.a.length < Keccak.rate ∧ inputs.b.length < Keccak.rate ∧
      inputs.c.length < Keccak.rate ∧ inputs.d.length < Keccak.rate then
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

/-- Feed each group of four chain outputs straight into the compressor's
nine-lane encoding. This avoids building a list of 72 endpoints per leaf. -/
@[specialize] def endpointWords (batch : Nat → Four Node → Four Node) :
    Nat → Nat → Words → Words
  | start, n + 1, a :: b :: c :: d :: e :: f :: g :: h :: i :: rest =>
    let ys := batch start (ShakeChains.unpackFour a b c d e f g h i)
    Compression.packFour ys.a ys.b ys.c ys.d (endpointWords batch (start + 4) n rest)
  | _, _, _ => []

def leafWords (P : Bytes) (leaf : Nat) (ws : Words) : Words :=
  let template := withHeight (chainHeader P leaf)
  let ends := endpointWords (fun j nodes ↦ Chain18.run
    ⟨template j, template (j + 1), template (j + 2), template (j + 3)⟩ nodes 0 (W - 1))
    0 (V / 4) ws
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

def generate (P S : Bytes) (first count : Nat) : List Node :=
  mapInFours (wotsPkNode P S) (run P S) (List.range' first count)

end leanXMSS.Fast.LeafBatch
