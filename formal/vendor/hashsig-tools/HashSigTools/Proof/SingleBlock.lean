module

public import HashSigTools.Fast.SingleBlock
public import HashSigTools.Proof.Pack

@[expose] public section

open HashSigTools
namespace FastKeccak

private theorem byteRange : List.range 8 = [0,1,2,3,4,5,6,7] := rfl

theorem readWord_eq (bytes : Array UInt8) (i : Nat) :
    readWord bytes (8 * i) = littleEndianLaneArray bytes i := by
  simp [readWord, byte, littleEndianLaneArray, byteRange]

theorem padSingle_eq (data : List UInt8) :
    padSingle data = (Keccak.padBlock Keccak.padFirst data).toArray := by
  unfold padSingle Keccak.padBlock Keccak.rate
  rw [← List.toArray_replicate, List.append_toArray, List.modify_toArray, List.modify_toArray]

theorem singleInit_eq (bytes : Array UInt8) :
    unpack (singleInit bytes) =
      Vector.ofFn (fun i : Fin 25 =>
        if i.val < 17 then littleEndianLaneArray bytes i else 0) := by
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [singleInit, loadBlock, unpack, ← readWord_eq]

theorem pack_unpack (a : Packed) : pack (unpack a) = a := by
  cases a
  rfl

private theorem vectorDigest_unpack (state : Packed) :
    vectorDigest (unpack state) = packedDigest state := rfl

private theorem absorbZero_eq (data : List UInt8) :
    Id.run (absorbArray keccakF1600 Keccak.padFirst 0 (Vector.replicate 25 0) data) =
      keccakF1600 (unpack (singleInit (padSingle data))) := by
  unfold absorbArray absorbBlockArray
  apply congrArg keccakF1600
  rw [singleInit_eq, padSingle_eq]
  apply congrArg Vector.ofFn
  funext i
  simp [Keccak.lane, Array.getD_eq_getD_getElem?]

theorem singleDigest_eq (data : List UInt8) (h : data.length < Keccak.rate) :
    singleDigest data = Id.run (keccak256Array keccakF1600 data) := by
  have hn : data.length / Keccak.rate = 0 := Nat.div_eq_of_lt h
  change singleDigest data =
    vectorDigest (Id.run (absorbArray keccakF1600 Keccak.padFirst
      (data.length / Keccak.rate) (Vector.replicate 25 0) data))
  rw [hn, absorbZero_eq]
  unfold singleDigest keccakF1600
  rw [pack_unpack, vectorDigest_unpack]

theorem byte_list (data : List UInt8) (i : Nat) :
    byte data.toArray i = (data[i]?.getD 0).toUInt64 := by
  simp [byte, Array.getD_eq_getD_getElem?]

theorem padSingle_byte (data : List UInt8) (hd : data.length < 135) (i : Nat) :
    byte (padSingle data) i =
      if i < data.length then byte data.toArray i
      else if i = data.length then 1 else if i = 135 then 0x80 else 0 := by
  rw [padSingle_eq, byte_list]
  simp only [Keccak.padBlock, Keccak.rate, Keccak.padFirst, Keccak.padLast,
    List.getElem?_modify, List.getElem?_append, List.getElem?_replicate, byte_list]
  by_cases hi : i < data.length
  · have hlast : 135 ≠ i := by omega
    have hfirst : data.length ≠ i := by omega
    simp [hi, hlast, hfirst]
  · by_cases hlast : i = 135
    · subst i
      have hfirst : data.length ≠ 135 := by omega
      have hpad : 135 - data.length < 136 - data.length := by omega
      simp [hi, hfirst, Ne.symm hfirst, hpad]
    · by_cases hfirst : i = data.length
      · subst i
        have hspace : 0 < 136 - data.length := by omega
        simp [Ne.symm hlast, hspace]
      · simp only [hi, hlast, hfirst, Ne.symm hlast, Ne.symm hfirst, ↓reduceIte]
        split <;> rfl

private theorem sparseByte (data : List UInt8) (hd : data.length < 128) (i : Nat) (hi : i < 128) :
    byte (padSingle data) i = byte (data.toArray.push Keccak.padFirst) i := by
  rw [padSingle_byte data (by omega), List.push_toArray, byte_list, byte_list]
  simp only [List.getElem?_append, Keccak.padFirst]
  by_cases h : i < data.length
  · simp [h]
  · have hlast : i ≠ 135 := by omega
    by_cases hfirst : i = data.length
    · simp [hfirst]
    · have hdrop : i - data.length ≠ 0 := by omega
      simp [h, hfirst, hlast, hdrop]

private theorem sparseHighByte (data : List UInt8) (hd : data.length < 128) (i : Nat) (hi : 128 ≤ i) :
    byte (padSingle data) i = if i = 135 then 0x80 else 0 := by
  rw [padSingle_byte data (by omega)]
  have hdata : ¬ i < data.length := by omega
  have hfirst : i ≠ data.length := by omega
  simp [hdata, hfirst]

private theorem sparseWord (data : List UInt8) (hd : data.length < 128) (i : Nat) (hi : i + 7 < 128) :
    (if i < (data.toArray.push Keccak.padFirst).size then
      readWord (data.toArray.push Keccak.padFirst) i else 0) = readWord (padSingle data) i := by
  have hb (j : Nat) (hj : j ≤ 7) := sparseByte data hd (i + j) (by omega)
  simp only [readWord, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  split
  · rfl
  · rename_i h
    have hl : (data ++ [Keccak.padFirst]).length ≤ i := by simpa using Nat.le_of_not_gt h
    have hz (j : Nat) (hj : i ≤ j) : byte (data ++ [Keccak.padFirst]).toArray j = 0 := by
      rw [byte_list, List.getElem?_eq_none (by omega)]
      rfl
    simp (disch := omega) [hz]

private theorem sparseHighWord (data : List UInt8) (hd : data.length < 128) :
    readWord (padSingle data) 128 = 0x8000000000000000 := by
  simp (disch := decide) [readWord, sparseHighByte data hd]

theorem sparseInit_eq (data : List UInt8) (hd : data.length < 128) :
    sparseInit data = singleInit (padSingle data) := by
  simp (disch := decide) only [sparseInit, loadBlock, singleInit, Nat.reduceEqDiff, ↓reduceIte,
    sparseWord data hd, sparseHighWord data hd]

set_option maxHeartbeats 650000 in
private theorem unpack_xorRate (state block : Packed) :
    unpack (xorRate state block) = Vector.ofFn (fun i : Fin 25 ↦
      if i.val < 17 then Keccak.lane (unpack state) i ^^^ Keccak.lane (unpack block) i
      else Keccak.lane (unpack state) i) := by
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [xorRate, unpack, Keccak.lane]

theorem absorbPackedBlock_eq (state : Packed) (block : List UInt8) :
    unpack (absorbPackedBlock state block) = Id.run (absorbBlockArray keccakF1600 (unpack state) block) := by
  have hx : unpack (xorRate state (singleInit block.toArray)) =
      Vector.ofFn (fun i : Fin 25 ↦
        if i.val < 17 then Keccak.lane (unpack state) i ^^^ littleEndianLaneArray block.toArray i
        else Keccak.lane (unpack state) i) := by
    rw [unpack_xorRate, singleInit_eq]
    apply congrArg Vector.ofFn
    funext i
    by_cases hi : i.val < 17 <;> simp [hi, Keccak.lane]
  unfold absorbPackedBlock absorbBlockArray keccakF1600 Id.run
  dsimp only
  rw [← hx, pack_unpack]

theorem popWord_eq (data : List UInt8) :
    popWord data = (readWord data.toArray 0, data.drop 8) := by
  match data with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [popWord, readWord, byte_list]
    <;> rfl

private theorem readWord_drop (data : List UInt8) (i : Nat) :
    readWord (data.drop i).toArray 0 = readWord data.toArray i := by
  simp [readWord, byte_list, List.getElem?_drop]

theorem popRate_eq (data : List UInt8) :
    popRate data = (singleInit data.toArray, data.drop Keccak.rate) := by
  simp only [popRate, popWord_eq, List.drop_drop, Nat.reduceAdd, readWord_drop, singleInit,
    loadBlock, Keccak.rate]

private theorem singleInit_take (data : List UInt8) :
    singleInit (data.take Keccak.rate).toArray = singleInit data.toArray := by
  simp (disch := decide) [singleInit, loadBlock, readWord, byte_list, Keccak.rate]

theorem absorbWithPad_eq (first : UInt8) (n : Nat) (state : Packed) (data : List UInt8) :
    unpack (absorbWithPad first n state data) =
      Id.run (absorbArray keccakF1600 first n (unpack state) data) := by
  induction n generalizing state data with
  | zero =>
    simp only [absorbWithPad, popRate_eq]
    exact absorbPackedBlock_eq state _
  | succ n ih =>
    rw [absorbWithPad, popRate_eq]
    have h := absorbPackedBlock_eq state (data.take Keccak.rate)
    rw [absorbPackedBlock, singleInit_take] at h
    simp only [ih, h, absorbArray, Bind.bind, Id.run]

theorem absorbPacked_eq (n : Nat) (state : Packed) (data : List UInt8) :
    unpack (absorbPacked n state data) =
      Id.run (absorbArray keccakF1600 Keccak.padFirst n (unpack state) data) :=
  absorbWithPad_eq _ n state data

theorem keccak256Packed_eq (data : List UInt8) :
    keccak256Packed data = Id.run (keccak256Array keccakF1600 data) := by
  unfold keccak256Packed keccak256Array
  rw [← vectorDigest_unpack, absorbPacked_eq, unpack_pack]
  rfl

theorem keccak256Short_eq (data : List UInt8) :
    keccak256Short data = Id.run (keccak256Array keccakF1600 data) := by
  unfold keccak256Short
  dsimp only
  split
  · rw [sparseInit_eq _ ‹_›]
    apply singleDigest_eq
    unfold Keccak.rate
    omega
  · split
    · exact singleDigest_eq _ ‹_›
    · exact keccak256Packed_eq data

end FastKeccak
