module

public import Fast.Nodes
public import Proof.Fast.SingleBlock
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem wordBytes_eq : wordBytes = Keccak.wordBytes := by
  funext word
  rfl

theorem digestBytes_eq : digestBytes = Keccak.digestBytes := by
  funext digest
  exact congrArg (fun encode ↦ digest.toList.flatMap encode) wordBytes_eq

theorem byte_outside (data : Bytes) (i : Nat) (h : data.length ≤ i) :
    byte data.toArray i = 0 := by
  rw [byte_list, List.getElem?_eq_none h]
  rfl

theorem be4_bytes (step : Nat) :
    be 4 step = [(step >>> 24).toUInt8, (step >>> 16).toUInt8,
      (step >>> 8).toUInt8, step.toUInt8] := by
  change [(step / 16777216).toUInt8, (step / 65536).toUInt8,
    (step / 256).toUInt8, (step / 1).toUInt8] = _
  simp [Nat.shiftRight_eq_div_pow]

theorem be_length (width x : Nat) : (be width x).length = width := by
  simp [be]

theorem chainDataByte (head value : Bytes) (step : Nat) (hlen : head.length = 36) (i : Nat) :
    byte (head ++ be 4 step ++ value).toArray i =
      if i < 36 then byte head.toArray i
      else if i < 40 then byte (be 4 step).toArray (i - 36)
      else byte value.toArray (i - 40) := by
  simp only [byte_list, List.getElem?_append, List.length_append, hlen, be_length]
  split <;> rename_i h
  · split <;> rename_i h' <;> simp only [h, h', Nat.reduceAdd] at *
  · have hi : ¬ i < 36 := by omega
    simp [hi]

theorem chainBlock_eq (head value : Bytes) (step : Nat)
    (hh : head.length = 36) (hv : value.length = 18) :
    chainBlock (singleInit head.toArray) step (readNode value) =
      singleInit (padSingle (head ++ be 4 step ++ value)) := by
  have hd : (head ++ be 4 step ++ value).length = 58 := by simp [hh, hv, be_length]
  have hp := padSingle_byte (head ++ be 4 step ++ value) (by omega)
  simp only [chainBlock, readNode, singleInit, loadBlock, readWord, hp, hd, chainDataByte _ _ _ hh]
  simp [byte_outside, hh, hv, counterLane, UInt64.or_assoc, be4_bytes, byte_list]
  have fits (x : UInt8) : (x.toUInt64 <<< (8 : UInt64)) < (65536 : UInt64) := by
    change (x.toUInt64 <<< (8 : UInt64)).toNat < (65536 : UInt64).toNat
    have hx := x.toNat_lt
    simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
    change (x.toNat <<< 8) % 2 ^ 64 < 65536
    rw [Nat.shiftLeft_eq]
    omega
  rw [UInt64.mod_eq_of_lt (fits _)]

theorem upperByte (x : UInt64) : (x.toUInt16 >>> 8).toUInt8 = (x >>> 8).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.ushiftRight_eq']

theorem writeNode_digest (state : Packed) :
    writeNode (digestNode state) = (Keccak.digestBytes (packedDigest state)).take N := by
  unfold writeNode digestNode
  dsimp only
  rw [upperByte, UInt64.toUInt8_toUInt16, wordBytes_eq]
  unfold Keccak.digestBytes packedDigest Keccak.wordBytes N
  rfl

theorem hashNode_eq (P addr data : Bytes) :
    writeNode (hashNode (P ++ addr ++ data)) = Gen.th (M := Id) keccak P addr data := by
  let d := keccak256Short (P ++ addr ++ data)
  change writeNode ⟨d[0], d[1], d[2].toUInt16⟩ = (digestBytes d).take N
  have hd : #v[d[0], d[1], d[2], d[3]] = d := by
    apply Vector.ext
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  conv =>
    rhs
    rw [← hd]
  simp only [writeNode, upperByte, UInt64.toUInt8_toUInt16, digestBytes_eq, Keccak.digestBytes]
  rfl

theorem writeNode_length (node : Node) : (writeNode node).length = N := by
  simp [writeNode, wordBytes_eq, Keccak.wordBytes, N]

private theorem wordRoundTrip (x : UInt64) :
    x.toUInt8.toUInt64 ||| ((x >>> 8).toUInt8.toUInt64 <<< 8) |||
        ((x >>> 16).toUInt8.toUInt64 <<< 16) ||| ((x >>> 24).toUInt8.toUInt64 <<< 24) |||
        ((x >>> 32).toUInt8.toUInt64 <<< 32) ||| ((x >>> 40).toUInt8.toUInt64 <<< 40) |||
        ((x >>> 48).toUInt8.toUInt64 <<< 48) ||| ((x >>> 56).toUInt8.toUInt64 <<< 56) = x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8]

private theorem halfWordRoundTrip (x : UInt16) :
    (x.toUInt8.toUInt64 ||| ((x >>> 8).toUInt8.toUInt64 <<< 8)).toUInt16 = x := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt16.toUInt64_toUInt8, -UInt64.toUInt16_or]

theorem readNode_writeNode (node : Node) : readNode (writeNode node) = node := by
  rcases node with ⟨lo, mid, hi⟩
  have width : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp [readNode, writeNode, wordBytes_eq, Keccak.wordBytes, width, readWord, byte_list,
    -UInt64.toUInt64_toUInt8, -UInt16.toUInt64_toUInt8, -UInt64.toUInt16_or,
    wordRoundTrip, halfWordRoundTrip]

end leanXMSS.Fast
