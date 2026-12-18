module

public import Fast.Tree
public import HashSigTools.Proof.Eight
public import Proof.Fast.Nodes
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

private theorem appendByte (head tail : Bytes) (i : Nat) :
    byte (head ++ tail).toArray i =
      if i < head.length then byte head.toArray i else byte tail.toArray (i - head.length) := by
  simp only [byte_list, List.getElem?_append]
  split <;> rfl

theorem headerPrefix_length (P : Bytes) (kind keypair : Nat) (hP : P.length = N) :
    (headerPrefix P kind keypair).length = 34 := by
  simp [headerPrefix, hP, be_length, N]

private theorem headerPrefix_words (P value : Bytes) (kind keypair z i : Nat) :
    (headerPrefix P kind keypair ++ be 4 z) ++ be 4 i ++ value =
      P ++ adrs kind keypair z i ++ value := by
  simp [headerPrefix, adrs, List.append_assoc]

theorem heightBits_eq (height : Nat) :
    heightBits height = ((height >>> 24).toUInt8.toUInt64 <<< 16) |||
      ((height >>> 16).toUInt8.toUInt64 <<< 24) ||| ((height >>> 8).toUInt8.toUInt64 <<< 32) |||
      (height.toUInt8.toUInt64 <<< 40) := by
  have b (k : UInt32) (h : k = 8 ∨ k = 16 ∨ k = 24) :
      (height.toUInt32 >>> k).toUInt8 = (height >>> k.toNat).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rcases h with rfl | rfl | rfl <;>
      simp [Nat.toUInt32, Nat.toUInt8, Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat] <;> omega
  have b0 : height.toUInt32.toUInt8 = height.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt32, Nat.toUInt8]
  simp only [heightBits, b 8 (by decide), b 16 (by decide), b 24 (by decide), b0]
  rfl

theorem withHeight_eq (head : Bytes) (height : Nat) (hh : head.length = 34) :
    withHeight (singleInit head.toArray) height = singleInit (head ++ be 4 height).toArray := by
  have hout (i : Nat) (hi : 34 ≤ i) : head[i]? = none :=
    List.getElem?_eq_none (by simpa only [hh] using hi)
  simp only [withHeight, singleInit, loadBlock, readWord, appendByte head, hh]
  simp (disch := decide) [heightBits_eq, be4_bytes, byte_list, hout, UInt64.or_assoc]
  rfl

set_option maxHeartbeats 4000000 in
private theorem parentBlock_eq (head left right : Bytes) (index : Nat)
    (hh : head.length = 38) (hl : left.length = 20) (hr : right.length = 20) :
    parentBlock (singleInit head.toArray) index (readNode left) (readNode right) =
      singleInit (padSingle (head ++ be 4 index ++ (left ++ right))) := by
  have hd : (head ++ be 4 index ++ (left ++ right)).length = 82 := by
    simp [hh, hl, hr, be_length]
  have hp := padSingle_byte (head ++ be 4 index ++ (left ++ right)) (by omega)
  simp only [parentBlock, readNode, singleInit, loadBlock, readWord, hp, hd,
    chainDataByte _ _ _ hh, appendByte left right, hl]
  simp [byte_outside, hh, hl, hr, byte_list, Chain20.stepHigh_eq, Chain20.stepLow_eq,
    UInt64.or_assoc, be4_bytes]
  clear hp hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    interval_cases j <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

/-- The block reads only the low four bytes of each node's `hi` lane. -/
theorem parentBlock_mask (t : Packed) (i : Nat) (l r : Node) :
    parentBlock t i ⟨l.lo, l.mid, l.hi &&& 0xFFFFFFFF⟩ ⟨r.lo, r.mid, r.hi &&& 0xFFFFFFFF⟩ =
      parentBlock t i l r := by
  simp [parentBlock, UInt64.and_assoc]

theorem parentHash_mask_left (header : Packed) (z i : Nat) (l r : Node) :
    parentHash header z i ⟨l.lo, l.mid, l.hi &&& 0xFFFFFFFF⟩ r = parentHash header z i l r := by
  simp [parentHash, parentBlock, UInt64.and_assoc]

theorem parentHash_mask_right (header : Packed) (z i : Nat) (l r : Node) :
    parentHash header z i l ⟨r.lo, r.mid, r.hi &&& 0xFFFFFFFF⟩ = parentHash header z i l r := by
  simp [parentHash, parentBlock, UInt64.and_assoc]

private theorem shortDigest_eq (data : Bytes) (h : data.length < Keccak.rate) :
    (Keccak.digestBytes (singleDigest data)).take N = (keccak data).take N := by
  simp only [keccak, digestBytes_eq, keccak256Short_eq, ← singleDigest_eq data h]

/-- The packed parent hash applies the shared Keccak path to the byte encoding of a pair of nodes. -/
theorem parentHash_eq (P left right : Bytes) (kind keypair z i : Nat)
    (hP : P.length = N) (hl : left.length = N) (hr : right.length = N) :
    writeNode (parentHash (singleInit (headerPrefix P kind keypair).toArray)
      z i (readNode left) (readNode right)) =
      Gen.th (M := Id) keccak P (adrs kind keypair z i) (left ++ right) := by
  have hp := headerPrefix_length P kind keypair hP
  have hz : (headerPrefix P kind keypair ++ be 4 z).length = 38 := by simp [hp, be_length]
  unfold parentHash
  rw [withHeight_eq _ _ hp, parentBlock_eq _ _ _ _ hz hl hr, writeNode_digest]
  change (Keccak.digestBytes (singleDigest (_ ++ be 4 i ++ (left ++ right)))).take N = _
  rw [headerPrefix_words]
  exact shortDigest_eq _ (by simp [hP, hl, hr, adrs, be_length, N, Keccak.rate])

theorem treeParent_eq (P : Bytes) (z i : Nat) (left right : Node) (hP : P.length = N) :
    writeNode (parentHash (singleInit (treePrefix P).toArray) z i left right) =
      Gen.treeNode (M := Id) keccak P z i (writeNode left ++ writeNode right) := by
  have h := parentHash_eq P (writeNode left) (writeNode right) TREE 0 z i hP
    (writeNode_length left) (writeNode_length right)
  rw [readNode_writeNode, readNode_writeNode] at h
  unfold parentHash at h ⊢
  rwa [parentBlock_mask] at h

def writeLevels (levels : List (Array Node)) : List (List Bytes) :=
  levels.map fun level ↦ level.toList.map writeNode

theorem nodeAt_eq (levels : List (Array Node)) (z i : Nat) :
    nodeAt levels z i = ((writeLevels levels).getD z []).getD i [] := by
  simp only [nodeAt, writeLevels, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases levels[z]? <;> simp [List.getElem?_map, Array.getElem?_toList]

private theorem getD_writeNode (low : Array Node) (i : Nat) (hi : i < low.size) :
    writeNode (low.getD i ⟨0, 0, 0⟩) = (low.toList.map writeNode).getD i [] := by
  rw [← Array.getElem_eq_getD _ (h := hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, getElem?_pos low i hi]

theorem hashEight_eq (xs : Eight Packed) :
    hashEight xs = xs.map (fun x ↦ digestNode (permute x)) := by
  unfold hashEight
  split
  · rw [Eight.permute8_eq]; rfl
  · rw [permute4_eq, permute4_eq]; rfl

theorem parentRange_eq (input : Nat → Packed) (start n : Nat) :
    parentRange input start n =
      (List.range' start n).map fun i ↦ digestNode (permute (input i)) := by
  induction start, n using parentRange.induct input with
  | case1 start n ih =>
    rw [parentRange, hashEight_eq, ih]
    rfl
  | case2 start n h =>
    rw [parentRange.eq_2 _ _ _ h]
    apply mapInFours_eq
    intro xs
    simp only [permute4_eq, Four.map]

theorem parentLevel_eq (header : Packed) (height base : Nat) (low : Array Node) :
    parentLevel (withHeight header height) base low = (List.range (low.size / 2)).map fun i ↦
      parentHash header height (base + i) (low.getD (2 * i) ⟨0, 0, 0⟩)
        (low.getD (2 * i + 1) ⟨0, 0, 0⟩) := by
  rw [parentLevel, parentRange_eq, List.range_eq_range']
  rfl

theorem merkleNodes_eq (header : Packed)
    (hash : Nat → Nat → Bytes → Id Bytes)
    (h : ∀ z i l r, writeNode (parentHash header z i l r) = hash z i (writeNode l ++ writeNode r))
    (first : Nat)
    (height : Nat) (leaves : Array Node) :
    writeLevels (merkleNodes header first height leaves) =
      Gen.merkle hash first height (leaves.toList.map writeNode) := by
  induction height with
  | zero => rfl
  | succ height ih =>
    rw [merkleNodes, Gen.merkle, ← ih]
    simp only [parentLevel_eq]
    simp only [Bind.bind, Pure.pure, writeLevels, List.map_append, List.map_cons, List.map_nil,
      List.map_map]
    congr 2
    have lowEq : ((merkleNodes header first height leaves).map (fun x ↦ x.toList.map writeNode)).getLastD [] =
        ((merkleNodes header first height leaves).getLastD #[]).toList.map writeNode := by
      exact List.getLastD_map (a := (#[] : Array Node))
    rw [lowEq, List.length_map, Array.length_toList]
    rw [show ∀ {α β : Type} (xs : List α) (f : α → Id β),
      (xs.mapM f : List β) = xs.map f from fun _ _ ↦ List.idRun_mapM]
    apply List.map_congr_left
    intro i hi
    have hn := List.mem_range.mp hi
    let low := (merkleNodes header first height leaves).getLastD #[]
    have h0 : 2 * i < low.size := by
      change i < low.size / 2 at hn
      omega
    have h1 : 2 * i + 1 < low.size := by
      change i < low.size / 2 at hn
      omega
    change writeNode (parentHash header (height + 1) (first / 2 ^ (height + 1) + i) (low.getD (2 * i) ⟨0, 0, 0⟩)
      (low.getD (2 * i + 1) ⟨0, 0, 0⟩)) = hash (height + 1) (first / 2 ^ (height + 1) + i)
        ((low.toList.map writeNode).getD (2 * i) [] ++ (low.toList.map writeNode).getD (2 * i + 1) [])
    rw [h, getD_writeNode low _ h0, getD_writeNode low _ h1]

theorem treeNode_eq (P : Bytes) (height index : Nat) (children : Bytes) :
    treeNode P height index children = Gen.treeNode (M := Id) keccak P height index children := by
  unfold treeNode treeNodeWith
  split
  · rename_i h
    have hl : (children.take N).length = N := by simp [h.2, N]
    have hr : (children.drop N).length = N := by simp [h.2, N]
    have he := parentHash_eq P (children.take N) (children.drop N) TREE 0 height index h.1 hl hr
    rw [List.take_append_drop] at he
    exact he
  · rfl

end leanXMSS.Fast
