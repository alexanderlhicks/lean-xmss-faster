module

public import Fast.Search
public import HashSigTools.Proof.Eight
public import Proof.Fast.Nodes

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

private theorem byteWeight_eq (b : UInt8) :
    byteWeight b = UInt16.ofNat (b.toNat / 64 % 4 + b.toNat / 16 % 4 + b.toNat / 4 % 4 + b.toNat / 1 % 4) := by
  simp [byteWeight, weights]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem laneWeight_eq (a b c d : UInt64) :
    laneWeight a b c = (Gen.digitsOf (digestBytes #v[a, b, c, d])).sum := by
  simp only [laneWeight, wordWeight, byteWeight_eq, ← UInt16.ofNat_add,
    UInt16.toNat_ofNat', Nat.add_assoc]
  rw [Nat.mod_eq_of_lt (by
    apply Nat.lt_of_le_of_lt
    · repeat' first | apply Nat.add_le_add | exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
    · decide)]
  rfl

theorem digestWeight_eq (s : Packed) :
    digestWeight s = (Gen.digitsOf (digestBytes (packedDigest s))).sum := by
  exact laneWeight_eq s.a00 s.a01 s.a02 s.a03

private theorem be_split (x : Nat) :
    be N x = be 18 (x / 65536) ++ be 2 (x % 65536) := by
  have hlo : be 2 (x % 65536) = be 2 x := by
    change [(x % 65536 / 256).toUInt8, (x % 65536 / 1).toUInt8] =
      [(x / 256).toUInt8, (x / 1).toUInt8]
    simp only [Nat.div_one]
    congr 1
    · apply UInt8.toNat_inj.mp
      change x % 65536 / 256 % 256 = x / 256 % 256
      omega
    · congr 1
      apply UInt8.toNat_inj.mp
      change x % 65536 % 256 = x % 256
      omega
  rw [hlo]
  unfold be
  rw [show N = 2 + 18 by rfl, List.range_add, List.reverse_append, List.map_append,
    ← List.map_reverse, List.map_map]
  simp only [Function.comp_def, Nat.pow_add, Nat.div_div_eq_div_mul, Nat.reducePow]

private theorem setLow_eq (headBytes suffix : Bytes) (low : Nat)
    (hh : headBytes.length = 18) (hs : 20 + suffix.length < 128) :
    setLow (sparseInit (headBytes ++ [0, 0] ++ suffix)) low =
      sparseInit (headBytes ++ be 2 low ++ suffix) := by
  have hl : be 2 low = [(low / 256).toUInt8, low.toUInt8] := by
    change [(low / 256).toUInt8, (low / 1).toUInt8] = _
    rw [Nat.div_one]
  rw [hl]
  simp only [setLow, sparseInit, loadBlock, List.push_toArray, List.size_toArray,
    List.length_append, List.length_cons, List.length_nil, hh, readWord, byte_list,
    List.getElem?_append]
  simp [hh, UInt64.or_assoc, show 16 < 20 + suffix.length + 1 by omega,
    show 16 < 20 + suffix.length by omega,
    show 17 < 20 + suffix.length by omega, show 18 < 20 + suffix.length by omega,
    show 19 < 20 + suffix.length by omega]
  rw [or_left_comm64 _ headBytes[16].toUInt64, or_left_comm64 _ headBytes[16].toUInt64,
    or_left_comm64 _ (headBytes[17].toUInt64 <<< 8), or_left_comm64 _ (headBytes[17].toUInt64 <<< 8)]

theorem weightTest_eq (suffix : Bytes) (high low : Nat) :
    (weightTest suffix high).eval low =
      (Gen.digitsOf (keccak (be 18 high ++ be 2 low ++ suffix))).sum := by
  unfold weightTest
  dsimp only
  split
  · rename_i h
    simp only [WeightTest.eval]
    rw [setLow_eq _ _ _ (be_length _ _) h, digestWeight_eq]
    have hd : (be 18 high ++ be 2 low ++ suffix).length < 128 := by
      simpa only [List.length_append, be_length] using h
    simp only [keccak, keccak256Short, hd, ↓reduceIte]
  · rfl

attribute [local irreducible] keccak Gen.digitsOf

private theorem searchLoop_eq (P root : Bytes) (e : Nat) (m : Bytes) (base : Nat)
    (limit start tried high low : Nat)
    (hh : high = (base + start) % 2 ^ (8 * N) / 65536)
    (hl : low = (base + start) % 2 ^ (8 * N) % 65536) :
    let suffix := P ++ root ++ FRAME ++ m ++ be 4 e
    searchLoop suffix limit high low (weightTest suffix high) tried =
      let result := Gen.randomizerTries (M := Id) keccak P root e m base limit start
      (result.1, tried + result.2) := by
  induction limit generalizing start tried high low with
  | zero => rfl
  | succ limit ih =>
    let suffix := P ++ root ++ FRAME ++ m ++ be 4 e
    let x := (base + start) % 2 ^ (8 * N)
    let R := be N x
    let ds := Gen.digitsOf (keccak (R ++ suffix))
    let rest := Gen.randomizerTries (M := Id) keccak P root e m base limit (start + 1)
    have hR : be 18 high ++ be 2 low = R := by rw [hh, hl, ← be_split]
    have hds : Gen.digits (M := Id) keccak P root e m R = ds := by
      simp only [Gen.digits, Gen.digestInput, Bind.bind, Pure.pure, ds, suffix, List.append_assoc]
    dsimp only
    rw [searchLoop, weightTest_eq, hR, Gen.randomizerTries]
    change (if ds.sum = T then (some (R, ds), tried + 1) else _) =
      (let result := if (Gen.digits (M := Id) keccak P root e m R).sum = T then
        (some (R, Gen.digits (M := Id) keccak P root e m R), 1) else (rest.1, rest.2 + 1)
       (result.1, tried + result.2))
    rw [hds]
    by_cases h : ds.sum = T
    · simp [h]
    · have hnext : (base + (start + 1)) % 2 ^ (8 * N) = (x + 1) % 2 ^ (8 * N) := by
        unfold x
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hx : x < 2 ^ (8 * N) := Nat.mod_lt _ (by decide)
      change high = x / 65536 at hh
      change low = x % 65536 at hl
      have tail : (if low = 65535 then
          searchLoop suffix limit ((high + 1) % 2 ^ 144) 0
            (weightTest suffix ((high + 1) % 2 ^ 144)) (tried + 1)
        else searchLoop suffix limit high (low + 1) (weightTest suffix high) (tried + 1)) =
          (rest.1, tried + 1 + rest.2) := by
        split
        · apply ih (start + 1) (tried + 1)
          all_goals rw [hnext]; simp only [N, Nat.reduceMul, Nat.reducePow] at hx ⊢; omega
        · apply ih (start + 1) (tried + 1)
          all_goals rw [hnext]; simp only [N, Nat.reduceMul, Nat.reducePow] at hx ⊢; omega
      simp only [h, ↓reduceIte]
      rw [tail]
      exact congrArg (fun count ↦ (rest.1, count)) (Nat.add_right_comm tried 1 rest.2)

attribute [local irreducible] digestWeight permute Eight.permute8

private theorem eval8_eq (test : WeightTest) (low : Nat) :
    test.eval8 low = ⟨⟨test.eval low, test.eval (low + 1), test.eval (low + 2),
      test.eval (low + 3)⟩, ⟨test.eval (low + 4), test.eval (low + 5),
      test.eval (low + 6), test.eval (low + 7)⟩⟩ := by
  cases test with
  | inl block => simp only [WeightTest.eval8, Eight.permute8_eq, Eight.map, Four.map, WeightTest.eval]
  | inr data => rfl

theorem search8_eq (suffix : Bytes) (limit high low : Nat) (weight : WeightTest) (tried : Nat) :
    search8 suffix limit high low weight tried = searchLoop suffix limit high low weight tried := by
  induction limit using Nat.strongRecOn generalizing high low weight tried with
  | ind limit ih =>
    match limit with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | n + 8 =>
      rw [search8]
      split
      · rename_i h
        have h0 : low ≠ 65535 := by omega
        have h1 : low + 1 ≠ 65535 := by omega
        have h2 : low + 2 ≠ 65535 := by omega
        have h3 : low + 3 ≠ 65535 := by omega
        have h4 : low + 4 ≠ 65535 := by omega
        have h5 : low + 5 ≠ 65535 := by omega
        have h6 : low + 6 ≠ 65535 := by omega
        have h7 : low + 7 ≠ 65535 := by omega
        simp only [eval8_eq, ih n (by omega), searchLoop, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte,
          Nat.add_assoc, Nat.reduceAdd, foundAt]
      · rw [searchLoop]
        simp only [ih (n + 7) (by omega), foundAt]

theorem randomizerTries_gen (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    randomizerTries P root e m base limit start =
      Gen.randomizerTries (M := Id) keccak P root e m base limit start := by
  unfold randomizerTries
  rw [search8_eq, searchLoop_eq _ _ _ _ base limit start 0 _ _ rfl rfl]
  simp only [Nat.zero_add]
  rfl

theorem randomizerTries_fst (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    (randomizerTries P root e m base limit start).1 =
      Gen.randomizer (M := Id) keccak P root e m base limit start := by
  rw [randomizerTries_gen]
  induction limit generalizing start with
  | zero => rfl
  | succ limit ih =>
    rw [Gen.randomizerTries, Gen.randomizer]
    dsimp only [Bind.bind, Pure.pure, Functor.map]
    split
    · rfl
    · exact ih _

namespace ParallelSearch

/-- Concatenating two search budgets preserves both the earliest hit and
the number of trials through that hit. The start is a search offset.
This handles wraparound of the encoded counter. -/
private theorem append (P root : Bytes) (e : Nat) (m : Bytes) (base a b start : Nat) :
    let f := randomizerTries P root e m base
    merge (f a start) (f b (start + a)) = f (a + b) start := by
  simp only [randomizerTries_gen]
  induction a generalizing start with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero, Gen.randomizerTries]
    simp [merge, offset, Pure.pure]
    rfl
  | succ a ih =>
    rw [Nat.succ_add, Gen.randomizerTries.eq_2, Gen.randomizerTries.eq_2]
    dsimp only [Bind.bind, Pure.pure, Functor.map]
    split
    · rfl
    · rw [← ih, show start + a.succ = start + 1 + a by omega]
      generalize Gen.randomizerTries (M := Id) keccak P root e m base a (start + 1) = x
      rcases x with ⟨_ | hit, tries⟩
      · simp only [merge, offset, Nat.add_right_comm tries 1]
      · rfl

private theorem collect_eq (P root : Bytes) (e : Nat) (m : Bytes)
    (base width n tail start : Nat) :
    let f := randomizerTries P root e m base
    collect (f tail (start + n * width)) (launch f width n start) =
      f (n * width + tail) start := by
  dsimp only
  induction n generalizing start with
  | zero => simp [launch, collect]
  | succ n ih =>
    rw [launch, collect, Nat.succ_mul, Nat.add_comm (n * width) width, ← Nat.add_assoc,
      ih, Nat.add_assoc]
    exact append _ _ _ _ _ _ _ _

private theorem window_eq (P root : Bytes) (e : Nat) (m : Bytes) (base width limit start : Nat) :
    let f := randomizerTries P root e m base
    window f width limit start = f limit start := by
  simp only [window, collect_eq, Nat.div_add_mod']

private theorem loop_eq (P root : Bytes) (e : Nat) (m : Bytes)
    (base width span tail n start tried : Nat) :
    let f := randomizerTries P root e m base
    loop f width span tail n start tried = offset tried (f (n * span + tail) start) := by
  dsimp only
  induction n generalizing start tried with
  | zero => simp only [loop, window_eq, Nat.zero_mul, Nat.zero_add]
  | succ n ih =>
    simp only [loop, window_eq, Nat.succ_mul]
    rw [Nat.add_comm (n * span) span, Nat.add_assoc, ← append]
    generalize randomizerTries P root e m base span start = r
    rcases r with ⟨_ | hit, count⟩
    · simp only [merge, ih, offset, Nat.add_assoc]
    · rfl

theorem randomizerTriesUsing_eq (parallel : Bool) (P root : Bytes) (e : Nat) (m : Bytes)
    (base limit start : Nat) :
    randomizerTriesUsing parallel P root e m base limit start =
      randomizerTries P root e m base limit start := by
  simp only [randomizerTriesUsing, loop_eq, Nat.div_add_mod', offset, Nat.zero_add]
  split <;> rfl

end ParallelSearch

end leanXMSS.Fast
