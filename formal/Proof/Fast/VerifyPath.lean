module

public import Fast.VerifyPath
public import Proof.Fast.Recover
public import Proof.Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem popNode_eq (data : Bytes) :
    popNode data = (readChainValue data, data.drop N) := by
  unfold popNode readPrefix
  split <;> rfl

theorem popNodes_eq (n : Nat) (data : Bytes) :
    popNodes popNode n data = (readNodes n data, data.drop (n * N)) := by
  induction n generalizing data with
  | zero => simp [popNodes, readNodes]
  | succ n ih =>
    simp only [popNodes, popNode_eq, ih, readNodes, List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- List view of the next n digits, used only in the equivalence proofs. -/
def digitsFrom (f : Nat → Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => f i :: digitsFrom f (i + 1) n

namespace Signature

theorem readPairsWith_eq (f : Nat → Nat) (buf : ByteArray) (n j pos i : Nat)
    (h : i + n * 36 ≤ buf.size) (k : i + n * 36 ≤ USize.size) :
    readPairsWith f Nat.succ buf n j pos i h k =
      readPairs buf n j (digitsFrom f pos (n * 2)) i h k := by
  induction n generalizing j pos i with
  | zero => rfl
  | succ n ih =>
    simp only [readPairs, readPairsWith, Nat.succ_mul, digitsFrom, List.tail_cons,
      List.headD_cons, ih]

theorem readPairs_eq (buf : ByteArray) (n j : Nat) (ds : List Nat) (i : Nat)
    (h : i + n * 36 ≤ buf.size) (k : i + n * 36 ≤ USize.size) :
    readPairs buf n j ds i h k = Recover.read (pop buf) (n * 2) j ds i := by
  induction n generalizing j ds i with
  | zero => rfl
  | succ n ih =>
    have first : i + 18 ≤ buf.size ∧ i + 18 ≤ USize.size := by omega
    have second : i + 18 + 18 ≤ buf.size ∧ i + 18 + 18 ≤ USize.size := by omega
    simp only [readPairs, readPairsWith, ih, Nat.succ_mul, Recover.read, pop, node, N,
      dite_eq_left first, dite_eq_left second]

theorem readWots_eq (buf : ByteArray) (i : Nat) (ds : List Nat) :
    readWots buf i ds = Recover.read (pop buf) V 0 ds i := by
  unfold readWots
  split
  · rw [readPairs_eq, show V / 2 * 2 = V by decide]
  · rfl

end Signature

/-- Reading directly into chain groups preserves the unread cursor as
well as the order and address of every recovered node. -/
private theorem read_merge_eq {α : Type} (pop : α → Node × α) (header : Packed)
    (ds : List Nat) (n i : Nat) (data : α) :
    let g := Recover.read pop n i (ds.drop i) data
    let values := popNodes pop n data
    (Recover.merge (ds.drop i) (Recover.run header 0 g.zero)
      (Recover.run header 1 g.one) (Recover.run header 2 g.two) g.done, g.path) =
      (((values.1.zipIdx i).map fun x ↦ Recover.single header (ds.getD x.2 0) x), values.2) := by
  induction n generalizing i data with
  | zero =>
    simp only [Recover.read, popNodes, Recover.run_eq, List.map_nil, List.zipIdx_nil]
    cases ds.drop i with
    | nil => rfl
    | cons d _ => match d with | 0 | 1 | 2 | _ + 3 => rfl
  | succ n ih =>
    have hd : (ds.drop i).headD 0 = ds.getD i 0 := by
      simp only [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    dsimp only
    rw [Recover.read, popNodes]
    simp only [Recover.Partition.prepend]
    cases pop data with
    | mk v rest =>
      specialize ih (i + 1) rest
      simp only [Recover.run_eq, Prod.mk.injEq] at ih
      rw [← List.tail_drop] at ih
      rw [List.zipIdx_cons, List.map_cons]
      dsimp only
      rw [← hd]
      generalize ds.drop i = digits at ih ⊢
      cases digits with
      | nil =>
        simp only [Recover.run_eq, List.map_cons, List.headD_nil, List.tail_nil, Recover.merge] at ih ⊢
        rw [ih.1, ih.2]
      | cons d digits =>
        simp only [List.tail_cons] at ih
        have done (k : Nat) : Recover.single header (k + 3) (v, i) = v := by
          simp [Recover.single, chainNodesWith, show 3 - (k + 3) = 0 by omega]
        match d with
        | 0 | 1 | 2 | _ + 3 =>
          simp only [List.headD_cons, List.tail_cons, Recover.merge, Recover.run_eq, List.map_cons,
            done, ih.1, ih.2]

theorem readEndpoints_eq {α : Type} (pop : α → Node × α) (header : Packed)
    (n : Nat) (ds : List Nat) (data : α) :
    Recover.readEndpoints pop header n ds data =
      (recoverNodes header ds (popNodes pop n data).1, (popNodes pop n data).2) := by
  rw [recoverNodes_eq]
  have h := read_merge_eq pop header ds n 0 data
  rw [List.drop_zero] at h
  exact h

theorem endpointsAndPath_eq (P : Bytes) (leaf : Nat) (sig : Bytes) (ds : List Nat) :
    endpointsAndPathWith popNode P leaf (sig.drop N) ds =
      (endpoints P leaf (sig.drop N) ds, sig.drop (N + V * N)) := by
  simp only [endpointsAndPathWith, readEndpoints_eq, popNodes_eq, endpoints, List.drop_drop,
    verifyHeader_eq, chainHeader, chainHead]

theorem climbPacked_eq {α : Type} (pop : α → Node × α) (header : Packed)
    (n z index : Nat) (state : Packed) (path : α) :
    climbPacked pop header n z index state path =
      climbLoop pop header n z index (digestNode state) path := by
  induction n generalizing z index state path with
  | zero => rfl
  | succ n ih =>
    unfold climbPacked at ih ⊢
    rw [climbPackedUsing, climbLoop]
    cases pop path
    dsimp only
    rw [ih, permuteThree_eq, pathBlock]
    split <;> rfl

theorem climbFull_eq (buf : ByteArray) (header : Packed)
    (n z index : Nat) (state : Packed) (i : Nat)
    (h : i + n * 18 ≤ buf.size) (k : i + n * 18 ≤ USize.size) :
    climbFull buf header n z index state i h k =
      climbPacked (Signature.pop buf) header n z index state i := by
  induction n generalizing z index state i with
  | zero => rfl
  | succ n ih =>
    have bounds : i + 18 ≤ buf.size ∧ i + 18 ≤ USize.size := by omega
    unfold climbPacked at ih ⊢
    rw [climbFull, climbPackedUsing, Signature.pop, Signature.node, dite_eq_left bounds, ih]
    rfl

theorem climbBuffer_eq (buf : ByteArray) (header : Packed) (n z index : Nat)
    (value : Node) (i : Nat) :
    climbBuffer buf header n z index value i =
      climbPath (Signature.pop buf) header n z index value i := by
  unfold climbBuffer climbPath
  split
  · exact climbFull_eq ..
  · rfl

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
