module

public import Fast.Driver
public import Scheme.Core.Reference
public import Proof.Fast.SingleBlock

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem digitsOf_sum (d : Bytes) :
    (Gen.digitsOf d).sum = ((List.range 18).map fun j ↦ byteSum (d.getD j 0)).sum := by
  simp only [Gen.digitsOf, V, byteSum, List.range, List.range.loop, List.map, List.sum_cons,
    List.sum_nil, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reducePow, Nat.div_one]
  omega

private theorem digestBytes_packed (s : Packed) :
    digestBytes (packedDigest s) = wordBytes s.a00 ++ wordBytes s.a01 ++ wordBytes s.a02 ++ wordBytes s.a03 := by
  simp [digestBytes, packedDigest, List.flatMap]

theorem digestSum_eq (s : Packed) :
    (Gen.digitsOf (digestBytes (packedDigest s))).sum = digestSum s := by
  rw [digitsOf_sum, digestBytes_packed]
  simp only [wordBytes, List.range, List.range.loop, List.map, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, digestSum, wordSum]
  omega

theorem laneByte_eq (x a : Nat) (s : UInt64) (hs : s.toNat + 8 ≤ 64) :
    laneByte (x >>> a).toUInt64 s = (x / 2 ^ (a + s.toNat) % 256).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
  simp only [laneByte, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    hmod, Nat.shiftRight_eq_div_pow, show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  have hr : x / 2 ^ (a + s.toNat) % 256 % 2 ^ 64 = x / 2 ^ (a + s.toNat) % 256 := Nat.mod_eq_of_lt (by omega)
  rw [hr]
  have h64 : (2 : Nat) ^ 64 = 2 ^ s.toNat * 2 ^ (64 - s.toNat) := by rw [← Nat.pow_add]; congr 1; omega
  have hdvd : 2 ^ 8 ∣ 2 ^ (64 - s.toNat) := Nat.pow_dvd_pow 2 (by omega)
  rw [h64, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem be_getElem? (width v k : Nat) (hk : k < width) :
    (be width v)[k]? = some ((v / 256 ^ (width - 1 - k)).toUInt8) := by
  have hl : k < (List.range width).length := by simpa using hk
  simp only [be, List.getElem?_map, List.getElem?_reverse hl, List.length_range]
  rw [List.getElem?_range (by omega)]
  rfl

theorem byte_be (v k : Nat) (hk : k < N) :
    byte (be N v).toArray k = (v / 2 ^ (8 * (N - 1 - k)) % 256).toUInt64 := by
  rw [byte_list, be_getElem? N v k hk, Option.getD_some, Nat.pow_mul]
  apply UInt64.toNat_inj.mp
  simp only [UInt8.toNat_toUInt64, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [show (2 : Nat) ^ 8 = 256 from rfl]
  omega

theorem withNumber_eq (template : Packed) (v : Nat) :
    withNumber template v = withRandomizer template (be N v) := by
  simp (disch := decide) only [withNumber, withRandomizer, swapBytes, readWord, laneByte_eq, byte_be]
  simp only [N, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, UInt64.reduceToNat]

section Template

variable (R rest : Bytes)

private def withR : Array UInt8 := (R ++ rest).toArray.push Keccak.padFirst
private def withZero : Array UInt8 := (List.replicate N 0 ++ rest).toArray.push Keccak.padFirst

private theorem sparse_high (hR : R.length = N) (j : Nat) (hj : N ≤ j) :
    byte (withR R rest) j = byte (withZero rest) j := by
  simp only [withR, withZero, List.push_toArray, byte_list, List.append_assoc]
  rw [List.getElem?_append_right (by omega : R.length ≤ j),
    List.getElem?_append_right (by simp; omega : (List.replicate N (0 : UInt8)).length ≤ j)]
  simp [hR]

private theorem sparse_low (j : Nat) (hj : j < R.length) :
    byte (withR R rest) j = byte R.toArray j := by
  simp only [withR, List.push_toArray, byte_list, List.append_assoc]
  rw [List.getElem?_append_left hj]

private theorem sparse_zero (j : Nat) (hj : j < N) : byte (withZero rest) j = 0 := by
  simp only [withZero, List.push_toArray, byte_list, List.append_assoc]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [hj]

private theorem word_high (hR : R.length = N) (off : Nat) (h : N ≤ off) :
    readWord (withR R rest) off = readWord (withZero rest) off := by
  simp only [readWord, sparse_high R rest hR _ (by omega : N ≤ off + 0), sparse_high R rest hR _ (by omega : N ≤ off + 1),
    sparse_high R rest hR _ (by omega : N ≤ off + 2), sparse_high R rest hR _ (by omega : N ≤ off + 3),
    sparse_high R rest hR _ (by omega : N ≤ off + 4), sparse_high R rest hR _ (by omega : N ≤ off + 5),
    sparse_high R rest hR _ (by omega : N ≤ off + 6), sparse_high R rest hR _ (by omega : N ≤ off + 7)]

private theorem word_low (hR : R.length = N) (off : Nat) (h : off + 8 ≤ N) :
    readWord (withR R rest) off = readWord R.toArray off := by
  have hl (k : Nat) (hk : k < 8) := sparse_low R rest (off + k) (by omega)
  simp only [readWord, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
    hl 4 (by decide), hl 5 (by decide), hl 6 (by decide), hl 7 (by decide)]

private theorem word_mixed (hR : R.length = N) :
    readWord (withR R rest) 16 =
      readWord (withZero rest) 16 ||| (byte R.toArray 16 ||| byte R.toArray 17 <<< 8) := by
  have hh (j : Nat) (hj : N ≤ j) := sparse_high R rest hR j hj
  simp only [readWord, Nat.reduceAdd, sparse_low R rest 16 (by unfold N at hR; omega),
    sparse_low R rest 17 (by unfold N at hR; omega), sparse_zero rest 16 (by decide), sparse_zero rest 17 (by decide),
    hh 18 (by decide), hh 19 (by decide), hh 20 (by decide), hh 21 (by decide), hh 22 (by decide),
    hh 23 (by decide), UInt64.zero_shiftLeft, UInt64.zero_or, UInt64.shiftLeft_zero]
  generalize byte R.toArray 16 = a, byte R.toArray 17 <<< 8 = b, byte (withZero rest) 18 <<< 16 = c,
    byte (withZero rest) 19 <<< 24 = d, byte (withZero rest) 20 <<< 32 = e, byte (withZero rest) 21 <<< 40 = f,
    byte (withZero rest) 22 <<< 48 = g, byte (withZero rest) 23 <<< 56 = h
  ac_rfl

theorem sparseInit_randomizer (hR : R.length = N) :
    sparseInit (R ++ rest) = withRandomizer (sparseInit (List.replicate N 0 ++ rest)) R := by
  have hsize : (withR R rest).size = (withZero rest).size := by simp [withR, withZero, hR]
  have hbig : 16 < (withR R rest).size := by simp [withR, hR, N]; omega
  have hw (off : Nat) (h : N ≤ off) := word_high R rest hR off h
  unfold sparseInit loadBlock withRandomizer
  rw [show (R ++ rest).toArray.push Keccak.padFirst = withR R rest from rfl,
    show (List.replicate N (0 : UInt8) ++ rest).toArray.push Keccak.padFirst = withZero rest from rfl]
  simp only [← hsize, Nat.reduceEqDiff, ↓reduceIte,
    show 0 < (withR R rest).size by omega, show 8 < (withR R rest).size by omega, hbig,
    word_low R rest hR 0 (by decide), word_low R rest hR 8 (by decide), word_mixed R rest hR,
    hw 24 (by decide), hw 32 (by decide), hw 40 (by decide), hw 48 (by decide), hw 56 (by decide),
    hw 64 (by decide), hw 72 (by decide), hw 80 (by decide), hw 88 (by decide), hw 96 (by decide),
    hw 104 (by decide), hw 112 (by decide), hw 120 (by decide)]

end Template

theorem be_length (width x : Nat) : (be width x).length = width := by simp [be]

theorem try_eq (P root : Bytes) (e : Nat) (m : Bytes) (v : Nat) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) :
    (digits P root e m (be N v)).sum = digestSum (permute (withNumber (searchTemplate P root e m) v)) := by
  have hframe : FRAME.length = 28 := by decide +kernel
  have hlen : (Gen.digestInput P root e m (be N v)).length < 128 := by
    simp [Gen.digestInput, be_length, hP, hroot, hm, hframe, N, MSG_LEN]
  have hsplit : Gen.digestInput P root e m (be N v) = be N v ++ (P ++ root ++ FRAME ++ m ++ be 4 e) := by
    simp [Gen.digestInput, List.append_assoc]
  simp only [digits, Gen.digits, Id.run, Bind.bind, Pure.pure, keccak, keccak256Short, hlen, ↓reduceIte]
  rw [← digestSum_eq, hsplit, sparseInit_randomizer _ _ (be_length N v), withNumber_eq, searchTemplate]

theorem searchLoop_eq (P root : Bytes) (e : Nat) (m : Bytes) (base : Nat) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) :
    ∀ limit start tried,
      (let r := searchLoop (searchTemplate P root e m) base limit start tried
       (r.1.map fun R ↦ (R, digits P root e m R), r.2)) =
        randomizerTries.loop P root e m base limit start tried
  | 0, _, _ => by rw [searchLoop, randomizerTries.loop]; rfl
  | limit + 1, start, tried => by
    rw [searchLoop, randomizerTries.loop]
    simp only [randomizerModulus, ← try_eq P root e m _ hP hroot hm]
    split
    · rfl
    · exact searchLoop_eq P root e m base hP hroot hm limit (start + 1) (tried + 1)

/-- The fast branch of `randomizerTries` is the loop over the reference's `digits`. -/
theorem randomizerTries_loop (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    randomizerTries P root e m base limit start = randomizerTries.loop P root e m base limit start 0 := by
  unfold randomizerTries
  split
  · rename_i h
    exact searchLoop_eq P root e m base h.1 h.2.1 h.2.2 limit start 0
  · rfl

section
attribute [local irreducible] keccak Gen.digits

/-- The loop's answer, without its count, is the reference's randomizer. -/
theorem loop_fst (P root : Bytes) (e : Nat) (m : Bytes) (base : Nat) :
    ∀ limit start tried, (randomizerTries.loop P root e m base limit start tried).1 =
      Id.run (Gen.randomizer (M := Id) keccak P root e m base limit start)
  | 0, _, _ => by rw [randomizerTries.loop, Gen.randomizer]; rfl
  | limit + 1, start, tried => by
    rw [randomizerTries.loop, Gen.randomizer]
    by_cases h : (digits P root e m (be N ((base + start) % 2 ^ (8 * N)))).sum = T
    · simp only [h, ↓reduceIte]
      simp only [digits, Id.run] at h ⊢
      simp only [Bind.bind, Pure.pure, h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      simp only [digits, Id.run] at h ⊢
      simp only [Bind.bind, h, ↓reduceIte]
      exact loop_fst P root e m base limit (start + 1) (tried + 1)

end

end leanXMSS.Fast