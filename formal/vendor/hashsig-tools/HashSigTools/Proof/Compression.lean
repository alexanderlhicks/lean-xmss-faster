module

public import HashSigTools.Fast.Compression
public import HashSigTools.Proof.SingleBlock

@[expose] public section

namespace FastKeccak.Compression

open HashSigTools

private theorem byteCases (i : Nat) (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

set_option maxHeartbeats 10000000 in
private theorem packFour_eq (a b c d : Node18) (rest : List UInt64) :
    (packFour a b c d rest).flatMap wordBytes =
      writeNode a ++ writeNode b ++ writeNode c ++ writeNode d ++ rest.flatMap wordBytes := by
  simp [packFour, wordBytes, writeNode]
  repeat' apply And.intro
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases byteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

private theorem groupWords_eq (nodes : List Node18) (h : nodes.length % 4 = 0) :
    (groupWords nodes).flatMap wordBytes = nodes.flatMap writeNode := by
  match nodes with
  | [] => rfl
  | [_] | [_, _] | [_, _, _] => simp at h
  | a :: b :: c :: d :: rest =>
    simp only [List.length_cons] at h
    rw [groupWords, packFour_eq, groupWords_eq rest (by omega)]
    simp [List.append_assoc]

private theorem wordBytes_eq : wordBytes = Keccak.wordBytes := by funext w; rfl

set_option maxHeartbeats 1500000 in
private theorem readWord_byte (data : Array UInt8) (start i : Nat) (hi : i < 8) :
    ((readWord data start >>> (8 * i).toUInt64).toUInt8) = (data[start + i]?).getD 0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rcases byteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases byteCases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [readWord, byte, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

private theorem getWordByte (data : Bytes) (off j : Nat) (hj : j < 8)
    (ho : off + j < data.length) :
    (wordBytes (readWord data.toArray off))[j]'(by simpa [wordBytes_eq, Keccak.wordBytes] using hj) =
      data[off + j] := by
  simpa [wordBytes_eq, Keccak.wordBytes, Nat.mul_comm, List.getElem?_eq_getElem ho] using
    readWord_byte data.toArray off j hj

private theorem prefixWords_eq (n : Nat) (bytes : Bytes) (rest : List UInt64)
    (h : bytes.length = n * 8) :
    (prefixWords n bytes rest).flatMap wordBytes = bytes ++ rest.flatMap wordBytes := by
  induction n generalizing bytes with
  | zero =>
    have : bytes = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst bytes
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have head : wordBytes (readWord bytes.toArray 0) = bytes.take 8 := by
      have hw (w : UInt64) : (wordBytes w).length = 8 := rfl
      apply List.ext_getElem (by rw [hw, List.length_take]; omega)
      intro i hi _
      rw [hw] at hi
      rw [List.getElem_take]
      simpa using getWordByte bytes 0 i hi (by omega)
    simp only [prefixWords, popWord_eq, List.flatMap_cons, head,
      ih (bytes.drop 8) (by rw [List.length_drop, h]; omega), ← List.append_assoc, List.take_append_drop]

set_option maxHeartbeats 2000000 in
private theorem popWord_roundTrip (w : UInt64) (rest : Bytes) :
    popWord (wordBytes w ++ rest) = (w, rest) := by
  refine Prod.ext ?_ rfl
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨j, k, hj, hk, rfl⟩ : ∃ j k : Nat, j < 8 ∧ k < 8 ∧ i = 8 * j + k :=
    ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  rcases byteCases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases byteCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [wordBytes, popWord, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', -UInt64.toUInt64_toUInt8]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem finishWords_eq (state : Packed) (ws : List UInt64) :
    finishWords state ws =
      absorbPacked ((ws.flatMap wordBytes).length / Keccak.rate) state (ws.flatMap wordBytes) := by
  unfold finishWords
  split
  · rename_i w0
    let words := [w0]
    have pad : Keccak.padBlock Keccak.padFirst (words.flatMap wordBytes) =
        (words ++ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000]).flatMap wordBytes := by rfl
    have count : (words.flatMap wordBytes).length / Keccak.rate = 0 := by
      simp [words, wordBytes, Keccak.rate]
    rw [absorbPacked, count]
    rw [absorbWithPad, pad]
    simp only [words, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      popRate, popWord_roundTrip]
  · rename_i w0 w1 w2 w3 w4 w5 w6
    let words := [w0, w1, w2, w3, w4, w5, w6]
    have pad : Keccak.padBlock Keccak.padFirst (words.flatMap wordBytes) =
        (words ++ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000]).flatMap wordBytes := by rfl
    have count : (words.flatMap wordBytes).length / Keccak.rate = 0 := by
      simp [words, wordBytes, Keccak.rate]
    rw [absorbPacked, count]
    rw [absorbWithPad, pad]
    simp only [words, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      popRate, popWord_roundTrip]
  · rename_i w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    let words := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13]
    have pad : Keccak.padBlock Keccak.padFirst (words.flatMap wordBytes) =
        (words ++ [1, 0, 0x8000000000000000]).flatMap wordBytes := by rfl
    have count : (words.flatMap wordBytes).length / Keccak.rate = 0 := by
      simp [words, wordBytes, Keccak.rate]
    rw [absorbPacked, count]
    rw [absorbWithPad, pad]
    simp only [words, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      popRate, popWord_roundTrip]
  · rfl

theorem absorbWords_eq (state : Packed) (ws : List UInt64) :
    absorbWords state ws =
      absorbPacked ((ws.flatMap wordBytes).length / Keccak.rate) state (ws.flatMap wordBytes) := by
  induction state, ws using absorbWords.induct with
  | case1 state w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 rest block ih =>
    rw [absorbWords, ih]
    have hw (w : UInt64) : (wordBytes w).length = 8 := rfl
    simp only [List.flatMap_cons, List.length_append, hw, Keccak.rate]
    have count (n : Nat) : 136 + n = n + 136 := Nat.add_comm _ _
    simp only [← Nat.add_assoc, Nat.reduceAdd, count, Nat.add_div_right _ (by decide : 0 < 136)]
    simp only [absorbPacked, absorbWithPad, popRate, popWord_roundTrip, block]
  | case2 state tail h => rw [absorbWords.eq_2 _ _ h, finishWords_eq]

theorem digest_eq (header : Bytes) (nodes : List Node18) :
    digest header nodes = keccak256Short (header ++ nodes.flatMap writeNode) := by
  unfold digest
  split
  · rename_i h
    rw [absorbWords_eq, prefixWords_eq _ _ _ h.1, groupWords_eq _ h.2,
      keccak256Short_eq, ← keccak256Packed_eq]
    rfl
  · rfl

end FastKeccak.Compression
