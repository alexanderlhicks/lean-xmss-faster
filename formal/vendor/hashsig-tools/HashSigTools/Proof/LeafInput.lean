module

public import HashSigTools.Fast.LeafInput
public import HashSigTools.Proof.SingleBlock
public import HashSigTools.Proof.Chain20

@[expose] public section

namespace FastKeccak.Leaf8

/-- A four-byte big-endian index. -/
def indexBytes (i : Nat) : List UInt8 :=
  [(i >>> 24).toUInt8, (i >>> 16).toUInt8, (i >>> 8).toUInt8, i.toUInt8]

private theorem highLane (a b c d e f : UInt8) (i : Nat) (rest : List UInt8) :
    (popWord (a :: b :: c :: d :: e :: f :: (indexBytes 0).take 2 ++ rest)).1 |||
        Chain20.stepHigh i =
      (popWord (a :: b :: c :: d :: e :: f :: (indexBytes i).take 2 ++ rest)).1 := by
  simp [popWord, indexBytes, Chain20.stepHigh_eq, UInt64.or_assoc]

private theorem rotate6 (a b c d e f x : UInt64) :
    a ||| (b ||| (c ||| (d ||| (e ||| (f ||| x))))) = x ||| (a ||| (b ||| (c ||| (d ||| (e ||| f))))) := by
  ac_rfl

private theorem lowLane (g h k l m n : UInt8) (i : Nat) (rest : List UInt8) :
    (popWord ((indexBytes 0).drop 2 ++ g :: h :: k :: l :: m :: n :: rest)).1 |||
        Chain20.stepLow i =
      (popWord ((indexBytes i).drop 2 ++ g :: h :: k :: l :: m :: n :: rest)).1 := by
  simp only [popWord, indexBytes, List.drop, List.cons_append, List.nil_append, Chain20.stepLow_eq,
    Nat.zero_shiftRight]
  simp [UInt64.or_assoc]
  rw [rotate6, UInt64.or_assoc]

set_option maxRecDepth 8192 in
/-- Inserting an index into an unpadded input leaves every other byte unchanged. The prefix is the
seed and the first ten address bytes; the suffix holds at least the six bytes of lane 4 after it. -/
theorem withLeaf_popRate (p s : List UInt8) (hp : p.length = 30) (hs : 6 ≤ s.length) (i : Nat) :
    withLeaf (popRate (p ++ (indexBytes 0 ++ s))).1 i =
      (popRate (p ++ (indexBytes i ++ s))).1 := by
  iterate 30
    obtain ⟨x, p, rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] from by
      intro h; rw [h] at hp; contradiction)
    simp only [List.length_cons, Nat.succ.injEq] at hp
  cases p <;> try contradiction
  iterate 6
    obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil (show s ≠ [] from by
      intro h; rw [h] at hs; simp at hs)
    simp only [List.length_cons] at hs
  unfold withLeaf popRate
  have h3 := highLane
  have h4 := lowLane
  simp only [indexBytes, List.take, List.drop, List.cons_append, List.nil_append] at h3 h4
  simp only [indexBytes, List.cons_append, List.nil_append]
  congr 1
  · exact h3 _ _ _ _ _ _ i _
  · exact h4 _ _ _ _ _ _ i _

theorem mapBatches_eq {β : Type} (batch : Eight Nat → Eight β) (tail : List Nat → List β)
    (f : Nat → β) (hb : ∀ xs, batch xs = xs.map f)
    (ht : ∀ xs, tail xs = xs.map f) (xs : List Nat) :
    mapBatches batch tail xs = xs.map f := by
  induction xs using mapBatches.induct batch with
  | case1 a b c d e g h i rest ih => rw [mapBatches, hb, ih]; rfl
  | case2 rest h => rw [mapBatches.eq_2 _ _ _ h, ht]

end FastKeccak.Leaf8

namespace FastKeccak.Leaf8

open HashSigTools

private theorem modify_append_right {α : Type} (f : α → α) (q r : List α) (n : Nat)
    (h : q.length ≤ n) : (q ++ r).modify n f = q ++ r.modify (n - q.length) f := by
  induction q generalizing n with
  | nil => simp
  | cons a q ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.modify_succ_cons, List.length_cons, Nat.succ_sub_succ]
      rw [ih n (by omega)]

/-- Padding leaves a prefix of the input unchanged. -/
theorem padBlock_append (first : UInt8) (q r : List UInt8) (h : q.length + r.length < Keccak.rate) :
    Keccak.padBlock first (q ++ r) =
      q ++ ((r ++ List.replicate (Keccak.rate - (q.length + r.length)) 0).modify r.length (· ^^^ first)).modify
        (Keccak.rate - 1 - q.length) (· ^^^ Keccak.padLast) := by
  unfold Keccak.padBlock
  rw [List.length_append, List.append_assoc,
    modify_append_right _ _ _ _ (by omega),
    modify_append_right _ _ _ _ (by simp only [Keccak.rate] at h ⊢; omega)]
  simp only [Nat.add_sub_cancel_left, Nat.sub_sub, Nat.add_comm 1]

theorem withLeaf_shakeBlock (p s : List UInt8) (hp : p.length = 30)
    (hs : 34 + s.length < Keccak.rate) (i : Nat) :
    withLeaf (shakeBlock (p ++ (indexBytes 0 ++ s))) i = shakeBlock (p ++ (indexBytes i ++ s)) := by
  have hl (j : Nat) : (indexBytes j).length = 4 := rfl
  have split (j : Nat) : p ++ (indexBytes j ++ s) = (p ++ indexBytes j) ++ s := by simp
  unfold shakeBlock
  rw [split, split, padBlock_append _ _ _ (by simp [hp, hl]; omega),
    padBlock_append _ _ _ (by simp [hp, hl]; omega)]
  simp only [List.length_append, hp, hl, List.append_assoc]
  rw [← withLeaf_popRate _ _ hp (by simp [Keccak.rate] at hs ⊢; omega) i]
  generalize (popRate _).1 = b
  have h3 : (pack (Vector.replicate 25 0)).a03 = 0 := rfl
  have h4 : (pack (Vector.replicate 25 0)).a04 = 0 := rfl
  simp only [withLeaf, xorRate, h3, h4, UInt64.zero_xor]

theorem singleInit_zeros (bytes : List UInt8) (k : Nat) :
    singleInit (bytes ++ List.replicate k 0).toArray = singleInit bytes.toArray := by
  have hb (j : Nat) : byte (bytes ++ List.replicate k 0).toArray j = byte bytes.toArray j := by
    unfold byte
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_append,
      List.getElem?_replicate]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_eq_none (by omega)]
      split <;> rfl
  simp only [singleInit, loadBlock, readWord, hb]

theorem withLeaf_singleInit (p : List UInt8) (hp : p.length = 30) (i : Nat) :
    withLeaf (singleInit (p ++ indexBytes 0).toArray) i = singleInit (p ++ indexBytes i).toArray := by
  rw [← singleInit_zeros _ 6, ← singleInit_zeros (p ++ indexBytes i) 6]
  have := withLeaf_popRate p (List.replicate 6 0) hp (by simp) i
  simpa only [popRate_eq, List.append_assoc] using this

end FastKeccak.Leaf8
