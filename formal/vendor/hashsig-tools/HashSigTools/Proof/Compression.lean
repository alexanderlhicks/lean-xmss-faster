module

public import HashSigTools.Fast.Compression
public import HashSigTools.Proof.SingleBlock

@[expose] public section

namespace FastKeccak.Compression

open HashSigTools

private theorem byteCases (i : Nat) (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

set_option maxHeartbeats 10000000 in
private theorem packTwo_eq (a b : Node20) (rest : List UInt64) :
    (packTwo a b rest).flatMap wordBytes =
      writeNode a ++ writeNode b ++ rest.flatMap wordBytes := by
  simp [packTwo, wordBytes, writeNode]
  repeat' apply And.intro
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases byteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

theorem pairWords_eq (nodes : List Node20) (h : nodes.length % 2 = 0) :
    (pairWords nodes).flatMap wordBytes = nodes.flatMap writeNode := by
  match nodes with
  | [] => rfl
  | [_] => simp at h
  | a :: b :: rest =>
    simp only [List.length_cons] at h
    rw [pairWords, packTwo_eq, pairWords_eq rest (by omega)]
    simp [List.append_assoc]

set_option maxHeartbeats 10000000 in
private theorem shift_word (c w : UInt64) :
    wordBytes ((c &&& (0xFFFF : UInt64)) ||| (w <<< 16)) ++ twoBytes (w >>> 48) =
      twoBytes c ++ wordBytes w := by
  simp [wordBytes, twoBytes]
  repeat' apply And.intro
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases byteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

theorem shift16_eq (c : UInt64) (ws : List UInt64) :
    (shift16 c ws).1.flatMap wordBytes ++ twoBytes (shift16 c ws).2 =
      twoBytes c ++ ws.flatMap wordBytes := by
  induction ws generalizing c with
  | nil => simp [shift16]
  | cons w rest ih =>
    simp only [shift16, List.flatMap_cons, List.append_assoc, ih]
    rw [← List.append_assoc, shift_word, List.append_assoc]

set_option maxHeartbeats 10000000 in
private theorem tail_bytes (t : UInt64) :
    wordBytes ((t &&& (0xFFFF : UInt64)) ||| 0x10000) = twoBytes t ++ [1, 0, 0, 0, 0, 0] := by
  simp [wordBytes, twoBytes]
  repeat' apply And.intro
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases byteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.ushiftRight_eq']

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

theorem prefixWords_eq (n : Nat) (bytes : Bytes) (rest : List UInt64)
    (h : n * 8 ≤ bytes.length) :
    (prefixWords n bytes rest).flatMap wordBytes =
      bytes.take (n * 8) ++ rest.flatMap wordBytes := by
  induction n generalizing bytes with
  | zero => simp [prefixWords]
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
      ih (bytes.drop 8) (by rw [List.length_drop]; omega)]
    rw [show (n + 1) * 8 = 8 + n * 8 by omega, List.take_add, List.append_assoc]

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
theorem finishTail_eq (state : Packed) (ws : List UInt64) (tail : UInt64) :
    finishTail state ws tail =
      absorbPacked ((ws.flatMap wordBytes ++ twoBytes tail).length / Keccak.rate) state
        (ws.flatMap wordBytes ++ twoBytes tail) := by
  unfold finishTail
  split
  · rename_i w0
    let t : UInt64 := (tail &&& (0xFFFF : UInt64)) ||| 0x10000
    have pad : Keccak.padBlock Keccak.padFirst ([w0].flatMap wordBytes ++ twoBytes tail) =
        [w0, t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000].flatMap wordBytes := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, t, tail_bytes]
      rfl
    have count : ([w0].flatMap wordBytes ++ twoBytes tail).length / Keccak.rate = 0 := by
      simp [wordBytes, twoBytes, Keccak.rate]
    rw [count, absorbPacked, absorbWithPad, pad]
    simp only [List.flatMap_cons, List.flatMap_nil, popRate, popWord_roundTrip]
    rfl
  · rename_i w0 w1 w2
    let t : UInt64 := (tail &&& (0xFFFF : UInt64)) ||| 0x10000
    have pad : Keccak.padBlock Keccak.padFirst ([w0, w1, w2].flatMap wordBytes ++ twoBytes tail) =
        [w0, w1, w2, t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000].flatMap wordBytes := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, t, tail_bytes]
      rfl
    have count : ([w0, w1, w2].flatMap wordBytes ++ twoBytes tail).length / Keccak.rate = 0 := by
      simp [wordBytes, twoBytes, Keccak.rate]
    rw [count, absorbPacked, absorbWithPad, pad]
    simp only [List.flatMap_cons, List.flatMap_nil, popRate, popWord_roundTrip]
    rfl
  · rfl

theorem absorbTail_eq (state : Packed) (ws : List UInt64) (tail : UInt64) :
    absorbTail state ws tail =
      absorbPacked ((ws.flatMap wordBytes ++ twoBytes tail).length / Keccak.rate) state
        (ws.flatMap wordBytes ++ twoBytes tail) := by
  induction state, ws, tail using absorbTail.induct with
  | case1 state w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 rest tail block ih =>
    rw [absorbTail, ih]
    have hw (w : UInt64) : (wordBytes w).length = 8 := rfl
    simp only [List.flatMap_cons, List.length_append, hw, Keccak.rate, List.append_assoc]
    simp only [← Nat.add_assoc, Nat.reduceAdd]
    have key (x y : Nat) : (136 + x + y) / 136 = (x + y) / 136 + 1 := by omega
    rw [key]
    simp only [absorbPacked, absorbWithPad, popRate, popWord_roundTrip, block]
  | case2 state ws tail h => rw [absorbTail.eq_2 _ _ _ h, finishTail_eq]

set_option maxHeartbeats 2000000 in
private theorem carry_bytes (a b : UInt8) :
    twoBytes (a.toUInt64 ||| (b.toUInt64 <<< 8)) = [a, b] := by
  simp only [twoBytes, List.cons.injEq, and_true]
  constructor <;>
  · apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases byteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

private theorem header_split (header : Bytes) (h : header.length = 42) :
    header.take 40 ++ twoBytes (headerCarry header) = header := by
  obtain ⟨a, b, hd⟩ : ∃ a b, header.drop 40 = [a, b] := by
    match hl : header.drop 40 with
    | [a, b] => exact ⟨a, b, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ =>
      have := congrArg List.length hl
      simp [List.length_drop, h] at this
  have ha : header.getD 40 0 = a := by
    have := congrArg (·[0]?) hd
    simp only [List.getElem?_drop] at this
    simp [List.getD_eq_getElem?_getD, this]
  have hb : header.getD 41 0 = b := by
    have := congrArg (·[1]?) hd
    simp only [List.getElem?_drop] at this
    simp [List.getD_eq_getElem?_getD, this]
  rw [headerCarry, ha, hb, carry_bytes, ← hd, List.take_append_drop]

theorem digest_eq (header : Bytes) (nodes : List Node20) :
    digest header nodes = keccak256Short (header ++ nodes.flatMap writeNode) := by
  unfold digest
  split
  · rename_i h
    have hs := shift16_eq (headerCarry header) (pairWords nodes)
    rw [pairWords_eq _ h.2] at hs
    generalize shift16 (headerCarry header) (pairWords nodes) = s at hs ⊢
    obtain ⟨lanes, tail⟩ := s
    dsimp only at hs ⊢
    rw [absorbTail_eq]
    have bytes : (prefixWords 5 header lanes).flatMap wordBytes ++ twoBytes tail =
        header ++ nodes.flatMap writeNode := by
      rw [prefixWords_eq _ _ _ (by omega), List.append_assoc, hs, ← List.append_assoc,
        header_split _ h.1]
    rw [bytes, keccak256Short_eq, ← keccak256Packed_eq]
    rfl
  · rfl

end FastKeccak.Compression
