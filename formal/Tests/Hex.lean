import Runner.Fast.Hex
import Runner.Protocol
import Proof.Fast.BatchVerify
import Proof.Fast.Driver

/-! The fast runner decodes the signature into a buffer. Check the bridge to the
shared decoder here so the runner itself imports neither proof code nor Mathlib. -/

namespace leanXMSS.Runner.Hex

open HashSigTools.Runner.Protocol

-- Definitionally equal to the private hexDigit in fromHex.go. The change in
-- go_pair below checks that this definition still matches the shared implementation.
private def digit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
  else throw s!"invalid hexadecimal character {c}"

private def asChar (b : UInt8) : Char := Char.ofNat b.toNat

-- Check all 256 byte values, including every possible UTF-8 leading byte.
set_option maxHeartbeats 1000000 in
private theorem nibble_ok : ∀ b : UInt8, nibble b ≤ 15 →
    String.utf8EncodeChar (asChar b) = [b] ∧
    (digit (asChar b)).toOption = some (nibble b).toNat := by
  decide +kernel

private theorem digit_ok (b : UInt8) (h : nibble b ≤ 15) :
    digit (asChar b) = .ok (nibble b).toNat := by
  have he := (nibble_ok b h).2
  cases hd : digit (asChar b) <;> simp [hd, Except.toOption] at he ⊢
  exact he

private theorem go_pair (a b : UInt8) (ha : nibble a ≤ 15) (hb : nibble b ≤ 15)
    (rest : List Char) (acc : List UInt8) :
    fromHex.go (asChar a :: asChar b :: rest) acc =
      fromHex.go rest ((16 * nibble a + nibble b) :: acc) := by
  rw [fromHex.go.eq_2]
  change (do
    let x ← digit (asChar a)
    let y ← digit (asChar b)
    fromHex.go rest ((16 * x + y).toUInt8 :: acc)) = _
  rw [digit_ok a ha, digit_ok b hb]
  dsimp only [Bind.bind, Except.bind]
  rw [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.ofNat_mul, UInt8.ofNat_toNat, UInt8.ofNat_toNat]
  rfl

private theorem decode_ok (src : ByteArray) (i : Nat) (out res : ByteArray)
    (h : decode src i out = some res) :
    ∃ cs : List Char, cs.flatMap String.utf8EncodeChar = src.data.toList.drop i ∧
      fromHex.go cs out.data.toList.reverse = .ok res.data.toList := by
  induction i, out using decode.induct src with
  | case1 i out hi a b good ih =>
    rw [decode, dite_eq_left hi, ite_eq_left good] at h
    obtain ⟨cs, encoded, result⟩ := ih h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    have ha := (nibble_ok src[i] good.1).1
    have hb := (nibble_ok src[i+1] good.2).1
    refine ⟨asChar src[i] :: asChar src[i+1] :: cs, ?_, ?_⟩
    · have h₁ : i < src.data.toList.length := by simpa using (show i < src.size by omega)
      have h₂ : i + 1 < src.data.toList.length := by simpa using hi
      rw [List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂]
      rw [List.flatMap_cons, List.flatMap_cons, ha, hb, encoded]
      rfl
    · rw [go_pair _ _ good.1 good.2]
      simpa only [ByteArray.data_push, Array.toList_push, List.reverse_append, List.reverse_singleton,
        List.cons_append, List.nil_append] using result
  | case2 i out hi a b bad =>
    rw [decode, dite_eq_left hi, ite_eq_right bad] at h
    contradiction
  | case3 out hi =>
    rw [decode, dite_eq_right hi, ite_eq_left rfl, Option.some.injEq] at h
    subst res
    refine ⟨[], ?_, ?_⟩
    · rw [List.drop_eq_nil_of_le (by simp)]
      rfl
    · rw [fromHex.go, List.reverse_reverse]
      rfl
  | case4 i out hi hne =>
    rw [decode, dite_eq_right hi, ite_eq_right hne] at h
    contradiction

theorem fromHexBuffer_eq (s : String) :
    fromHexBuffer s = List.toByteArray <$> fromHex s := by
  dsimp only [fromHexBuffer]
  split
  · rename_i res h
    obtain ⟨cs, encoded, result⟩ := decode_ok _ _ _ _ h
    have eq : String.ofList cs = s := by
      apply String.toByteArray_inj.mp
      apply ByteArray.ext
      change ((cs.flatMap String.utf8EncodeChar).toByteArray).data = _
      rw [encoded, List.drop_zero, List.data_toByteArray, Array.toArray_toList]
      rfl
    have hs : fromHex s = .ok res.data.toList := by
      unfold fromHex
      rw [← eq, String.toList_ofList]
      exact result
    rw [hs]
    apply congrArg Except.ok
    apply ByteArray.ext
    rw [List.data_toByteArray, Array.toArray_toList]
  · rfl

/-- For every parsed request the fast runner returns the same verdict or
the same input error as the list-based reference verifier. -/
theorem verifyRequest_eq (request : Lean.Json) :
    verifyRequest fromHexBuffer Fast.verifyBuffer request =
      verifyRequest fromHex (Spec.Ref.verify Keccak.keccakF1600) request := by
  unfold verifyRequest verificationInputWith
  cases bytes request "pk" <;> simp only [Bind.bind, Except.bind]
  cases bytes request "message" <;> simp only
  cases request.getObjValAs? String "signature" <;> simp only
  rename_i signature
  rw [fromHexBuffer_eq]
  cases fromHex signature <;> simp only [Functor.map, Except.map, Pure.pure, Except.pure]
  rw [Fast.verifyBuffer_eq, List.data_toByteArray, List.toList_toArray]

private theorem input_eq (row : Lean.Json) :
    verificationInputWith fromHexBuffer row =
      (fun x ↦ (x.1, x.2.1, x.2.2.toByteArray)) <$> verificationInputWith fromHex row := by
  unfold verificationInputWith
  cases bytes row "pk" <;> simp only [Bind.bind, Except.bind, Functor.map, Except.map]
  cases bytes row "message" <;> simp only
  cases row.getObjValAs? String "signature" <;> simp only
  rename_i signature
  rw [fromHexBuffer_eq]
  cases fromHex signature <;> rfl

private theorem inputs_eq (rows : List Lean.Json) :
    rows.mapM (verificationInputWith fromHexBuffer) =
      List.map (fun x ↦ (x.1, x.2.1, x.2.2.toByteArray)) <$>
        rows.mapM (verificationInputWith fromHex) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.mapM_cons, List.mapM_cons, ih, input_eq]
    cases verificationInputWith fromHex row <;> try rfl
    cases rows.mapM (verificationInputWith fromHex) <;> rfl

/-- For every parsed batch the fast runner returns the reference verdicts in order,
or the same input error. -/
theorem verifyManyRequest_eq (request : Lean.Json) :
    verifyManyRequest fromHexBuffer
        (fun xs ↦ Fast.verifyMany (xs.map fun (pk, m, sig) ↦ ⟨pk, m, sig⟩)) request =
      verifyManyRequest fromHex
        (List.map fun (pk, m, sig) ↦ Spec.Ref.verify Keccak.keccakF1600 pk m sig) request := by
  unfold verifyManyRequest
  cases request.getObjValAs? (List Lean.Json) "requests" <;>
    simp only [Bind.bind, Except.bind]
  rename_i rows
  rw [inputs_eq]
  cases rows.mapM (verificationInputWith fromHex) <;>
    simp only [Functor.map, Except.map, Pure.pure, Except.pure]
  rw [Fast.verifyMany_eq, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Fast.Verification.verify, Fast.verifyBuffer_eq,
    List.data_toByteArray, List.toList_toArray]

end leanXMSS.Runner.Hex

/-- info: 'leanXMSS.Runner.Hex.verifyRequest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.Runner.Hex.verifyRequest_eq

/-- info: 'leanXMSS.Runner.Hex.verifyManyRequest_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXMSS.Runner.Hex.verifyManyRequest_eq
