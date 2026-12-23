module

public import Fast.Signature
public import Proof.Fast.Wots

@[expose] public section

namespace leanXMSS.Fast.Signature

open Spec FastKeccak

theorem hasBytes_iff (n : Nat) (xs : Bytes) : hasBytes n xs = true ↔ xs.length = n := by
  induction n, xs using hasBytes.induct with
  | case1 n _ _ _ _ _ _ _ _ rest h =>
    rw [hasBytes, ite_eq_left h]
    simp only [List.length_cons]
    exact iff_of_false (by decide) (by omega)
  | case2 n _ _ _ _ _ _ _ _ rest h ih =>
    rw [hasBytes, ite_eq_right h, ih]
    simp only [List.length_cons]
    omega
  | case3 n tail short => rw [hasBytes.eq_2 n tail short, decide_eq_true_eq]

theorem fromList_eq (count : Nat) (xs : Bytes) :
    fromList count xs = (readNodes count xs, xs.drop (count * N)) := by
  induction count generalizing xs with
  | zero => simp [fromList, readNodes]
  | succ count ih =>
    rw [fromList.eq_def]
    dsimp only
    split
    · rw [ih, readNodes, Nat.succ_mul, Nat.add_comm (count * N), ← List.drop_drop]
      rfl
    · rfl

theorem listBody_eq (sig : Bytes) :
    listBody sig = (readNodes V (sig.drop (4 + N)), readNodes H (sig.drop (4 + N + V * N))) := by
  simp only [listBody, fromList_eq, List.drop_drop]

theorem slice_eq (sig : ByteArray) (off len : Nat) :
    slice sig off len = (sig.data.toList.drop off).take len := by
  simp [slice, ByteArray.data_extract]

theorem atOffset_eq (sig : ByteArray) (off : Nat) :
    atOffset sig off = readChainValue (sig.data.toList.drop off) := by
  unfold atOffset
  split
  · rename_i h
    change off + 20 ≤ sig.data.size at h
    simp (disch := omega) [node, word, readChainValue, popWord_eq, readWord, byte_list,
      List.getD_eq_getElem?_getD, List.getElem?_drop, List.drop_drop,
      Nat.add_assoc, ByteArray.getElem_eq_getElem_data]
    exact ⟨rfl, rfl, rfl⟩
  · rw [slice_eq, ← readChainValue_take]

theorem fromBuffer_eq (sig : ByteArray) (count off : Nat) :
    fromBuffer sig count off = readNodes count (sig.data.toList.drop off) := by
  induction count generalizing off with
  | zero => rfl
  | succ count ih => rw [fromBuffer, atOffset_eq, ih, readNodes, List.drop_drop]

theorem bufferBody_eq (sig : ByteArray) :
    bufferBody sig = listBody sig.data.toList := by
  rw [bufferBody, fromBuffer_eq, fromBuffer_eq, listBody_eq]

end leanXMSS.Fast.Signature
