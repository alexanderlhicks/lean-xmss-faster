module

public import Fast.VerifyPath
public import Proof.Fast.Recover
public import Proof.Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem popNode_eq (data : Bytes) :
    popNode data = (readChainValue data, data.drop N) := by
  unfold popNode
  split <;> rfl

theorem popNodes_eq (n : Nat) (data : Bytes) :
    popNodes popNode n data = (readNodes n data, data.drop (n * N)) := by
  induction n generalizing data with
  | zero => simp [popNodes, readNodes]
  | succ n ih =>
    simp only [popNodes, popNode_eq, ih, readNodes, List.drop_drop, Nat.succ_mul, Nat.add_comm]

theorem endpointsAndPath_eq (P : Bytes) (leaf : Nat) (sig : Bytes) (ds : List Nat) :
    endpointsAndPathWith popNode P leaf (sig.drop N) ds =
      (endpoints P leaf (sig.drop N) ds, sig.drop (N + V * N)) := by
  simp only [endpointsAndPathWith, popNodes_eq, Recover.endpoints_eq, endpoints, List.drop_drop,
    verifyHeader_eq, chainHeader, chainHead]

theorem climbPacked_eq {α : Type} (pop : α → Node × α) (header : Packed)
    (n z index : Nat) (state : Packed) (path : α) :
    climbPacked pop header n z index state path =
      climbLoop pop header n z index (digestNode state) path := by
  induction n generalizing z index state path with
  | zero => rfl
  | succ n ih =>
    rw [climbPacked, climbLoop]
    cases pop path
    dsimp only
    rw [ih]
    split <;> rfl

theorem climbPath_eq {α : Type} (pop : α → Node × α) (header : Packed)
    (n z index : Nat) (value : Node) (path : α) :
    climbPath pop header n z index value path =
      climbLoop pop header n z index value path := by
  unfold climbPath
  rw [climbPacked_eq]
  simp [digestNode]

theorem climbLoop_eq (header : Packed) (e n z : Nat) (value : Node) (path : Bytes) :
    climbLoop popNode header n z (e / 2 ^ z) value path =
      ((readNodes n path).zipIdx z).foldl (climbStep header e) value := by
  induction n generalizing z value path with
  | zero => rfl
  | succ n ih =>
    simp only [climbLoop, popNode_eq, readNodes, List.zipIdx_cons, List.foldl_cons]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, ih]
    rfl

namespace Signature

private theorem fullByte_eq (buf : ByteArray) (i : Nat)
    (h : i + 18 ≤ buf.size ∧ i + 18 ≤ USize.size) (j : Fin 18) :
    fullByte buf i h j = (buf.data.toList[i + j.val]?.getD 0).toUInt64 := by
  have hj : i + j.val < buf.data.toList.length := by
    rw [Array.length_toList, ByteArray.size_data]
    omega
  rw [List.getElem?_eq_getElem hj, Array.getElem_toList]
  change (buf.get _ _).toUInt64 = (buf.get (i + j.val) _).toUInt64
  congr 2
  exact offset_eq i h.2 j

theorem node_eq (buf : ByteArray) (i : Nat) :
    node buf i = readChainValue (buf.data.toList.drop i) := by
  unfold node
  split
  · simp only [packNode, fullByte_eq, readChainValue, popWord_eq, readWord, byte_list,
      List.getD_eq_getElem?_getD, List.getElem?_drop, UInt64.shiftLeft_zero]
    rfl
  · rfl

theorem popNodes_eq (buf : ByteArray) (n i : Nat) :
    popNodes (pop buf) n i = (readNodes n (buf.data.toList.drop i), i + n * N) := by
  induction n generalizing i with
  | zero => simp [popNodes, readNodes]
  | succ n ih =>
    simp only [popNodes, pop, node_eq, ih, readNodes, List.drop_drop, Nat.succ_mul]
    rw [Nat.add_assoc, Nat.add_comm N]

theorem climbLoop_eq (buf : ByteArray) (header : Packed) (n z index : Nat) (v : Node) (i : Nat) :
    climbLoop (pop buf) header n z index v i =
      climbLoop popNode header n z index v (buf.data.toList.drop i) := by
  induction n generalizing z index v i with
  | zero => rfl
  | succ n ih => simp only [climbLoop, pop, node_eq, popNode_eq, List.drop_drop, ih]

end Signature

end leanXMSS.Fast
