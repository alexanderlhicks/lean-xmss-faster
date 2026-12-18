module

public import Fast.Nodes
public import Proof.Fast.SingleBlock
public import HashSigTools.Proof.Chain20
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- With `UInt64.or_comm`, lets `simp` put a disjunction of lanes in a canonical order. -/
theorem or_left_comm64 (a b c : UInt64) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← UInt64.or_assoc, UInt64.or_comm a b, UInt64.or_assoc]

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

theorem chainDataByte (head value : Bytes) (step : Nat) (hlen : head.length = 38) (i : Nat) :
    byte (head ++ be 4 step ++ value).toArray i =
      if i < 38 then byte head.toArray i
      else if i < 42 then byte (be 4 step).toArray (i - 38)
      else byte value.toArray (i - 42) := by
  simp only [byte_list, List.getElem?_append, List.length_append, hlen, be_length]
  split <;> rename_i h
  · split <;> rename_i h' <;> simp only [h, h', Nat.reduceAdd] at *
  · have hi : ¬ i < 38 := by omega
    simp [hi]

theorem byte_shift8_lt (x : UInt8) : (x.toUInt64 <<< (8 : UInt64)) < (65536 : UInt64) := by
  change (x.toUInt64 <<< (8 : UInt64)).toNat < (65536 : UInt64).toNat
  have hx := x.toNat_lt
  simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  change (x.toNat <<< 8) % 2 ^ 64 < 65536
  rw [Nat.shiftLeft_eq]
  omega

set_option maxHeartbeats 4000000 in
theorem chainBlock_eq (head value : Bytes) (step : Nat)
    (hh : head.length = 38) (hv : value.length = 20) :
    chainBlock (singleInit head.toArray) step (readNode value) =
      singleInit (padSingle (head ++ be 4 step ++ value)) := by
  have hd : (head ++ be 4 step ++ value).length = 62 := by simp [hh, hv, be_length]
  have hp := padSingle_byte (head ++ be 4 step ++ value) (by omega)
  simp only [chainBlock, readNode, singleInit, loadBlock, readWord, hp, hd, chainDataByte _ _ _ hh]
  simp [byte_outside, hh, hv, Chain20.stepHigh_eq, Chain20.stepLow_eq, UInt64.or_assoc, be4_bytes, byte_list]
  clear hp hd
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

theorem maskBytes (x : UInt64) : (wordBytes (x &&& 0xFFFFFFFF)).take 4 = (wordBytes x).take 4 := by
  simp only [wordBytes, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp [BitVec.ushiftRight_eq']

theorem writeNode_digest (state : Packed) :
    writeNode (digestNode state) = (Keccak.digestBytes (packedDigest state)).take N := by
  unfold writeNode digestNode
  dsimp only
  rw [maskBytes, wordBytes_eq]
  unfold Keccak.digestBytes packedDigest Keccak.wordBytes N
  rfl

theorem hashNode_eq (P addr data : Bytes) :
    writeNode (hashNode (P ++ addr ++ data)) = Gen.th (M := Id) keccak P addr data := by
  let d := keccak256Short (P ++ addr ++ data)
  change writeNode ⟨d[0], d[1], d[2] &&& 0xFFFFFFFF⟩ = (digestBytes d).take N
  have hd : #v[d[0], d[1], d[2], d[3]] = d := by
    apply Vector.ext
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  conv =>
    rhs
    rw [← hd]
  simp only [writeNode, maskBytes, digestBytes_eq, Keccak.digestBytes]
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

private theorem hiRoundTrip (x : UInt64) :
    (x.toUInt8.toUInt64 ||| ((x >>> 8).toUInt8.toUInt64 <<< 8) |||
        ((x >>> 16).toUInt8.toUInt64 <<< 16) ||| ((x >>> 24).toUInt8.toUInt64 <<< 24)) &&& 0xFFFFFFFF =
      x &&& 0xFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8]

/-- Reading a written node keeps its 20 bytes and clears the unused high half of `hi`. -/
theorem readNode_writeNode (node : Node) :
    readNode (writeNode node) = ⟨node.lo, node.mid, node.hi &&& 0xFFFFFFFF⟩ := by
  rcases node with ⟨lo, mid, hi⟩
  have width : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp [readNode, writeNode, wordBytes_eq, Keccak.wordBytes, width, readWord, byte_list,
    -UInt64.toUInt64_toUInt8, wordRoundTrip]
  exact hiRoundTrip hi

/-- The chain block reads only the low four bytes of the node's `hi` lane. -/
theorem chainStep_mask (t : Packed) (n : Node) (step : Nat) :
    chainStep t ⟨n.lo, n.mid, n.hi &&& 0xFFFFFFFF⟩ step = chainStep t n step := by
  simp [chainStep, chainBlock, UInt64.and_assoc]

/-- Two nodes with the same bytes read back identically. -/
theorem readNode_congr {a b : Node} (h : writeNode a = writeNode b) :
    (⟨a.lo, a.mid, a.hi &&& 0xFFFFFFFF⟩ : Node) = ⟨b.lo, b.mid, b.hi &&& 0xFFFFFFFF⟩ := by
  rw [← readNode_writeNode, ← readNode_writeNode, h]

set_option maxHeartbeats 1500000 in
private theorem readWord_byte (data : Array UInt8) (start i : Nat) (hi : i < 8) :
    ((readWord data start >>> (8 * i).toUInt64).toUInt8) = (data[start + i]?).getD 0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;>
    simp [readWord, byte, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

private theorem getWordByte (data : Bytes) (off j : Nat) (hj : j < 8)
    (ho : off + j < data.length) :
    (wordBytes (readWord data.toArray off))[j]'(by simpa [wordBytes_eq, Keccak.wordBytes] using hj) =
      data[off + j] := by
  simpa [wordBytes_eq, Keccak.wordBytes, Nat.mul_comm, List.getElem?_eq_getElem ho] using
    readWord_byte data.toArray off j hj

set_option maxHeartbeats 1000000 in
theorem writeNode_readNode (data : Bytes) (h : data.length = N) :
    writeNode (readNode data) = data := by
  have hn : data.length = 20 := h
  have hl (x : UInt64) : (wordBytes x).length = 8 := by simp [wordBytes_eq, Keccak.wordBytes]
  apply List.ext_getElem (by rw [writeNode_length, h])
  intro i hi hdata
  simp only [writeNode, readNode]
  rw [List.getElem_append]
  split <;> rename_i hh
  · rw [List.getElem_append]
    split <;> rename_i hi'
    · simpa only [Nat.zero_add] using getWordByte data 0 i (by rwa [hl] at hi') (by simpa)
    · simp only [List.length_append, hl] at hh hi'
      simp only [hl]
      have he : 8 + (i - 8) = i := by omega
      simpa only [he] using getWordByte data 8 (i - 8) (by omega) (by omega)
  · rw [List.length_append, hl, hl] at hh
    simp only [List.length_append, hl, maskBytes, List.getElem_take]
    have he : 16 + (i - 16) = i := by omega
    simpa only [he] using getWordByte data 16 (i - 16) (by omega) (by omega)

end leanXMSS.Fast
