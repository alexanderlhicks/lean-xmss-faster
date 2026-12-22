module

public import HashSigTools.Fast.Chain20
public import HashSigTools.Proof.Four

@[expose] public section

namespace FastKeccak.Chain20

theorem stepHigh_eq (step : Nat) :
    stepHigh step = ((step >>> 24).toUInt8.toUInt64 <<< 48) ||| ((step >>> 16).toUInt8.toUInt64 <<< 56) := by
  have b (k : UInt32) (h : k = 16 ∨ k = 24) :
      (step.toUInt32 >>> k).toUInt8 = (step >>> k.toNat).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rcases h with rfl | rfl <;>
      simp [Nat.toUInt32, Nat.toUInt8, Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat] <;> omega
  simp only [stepHigh, b 16 (by decide), b 24 (by decide)]
  rfl

theorem stepLow_eq (step : Nat) :
    stepLow step = (step >>> 8).toUInt8.toUInt64 ||| (step.toUInt8.toUInt64 <<< 8) := by
  have b8 : (step.toUInt32 >>> 8).toUInt8 = (step >>> 8).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt32, Nat.toUInt8, Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat] <;> omega
  have b0 : step.toUInt32.toUInt8 = step.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt32, Nat.toUInt8] <;> omega
  simp only [stepLow, b8, b0]

private theorem nextState_eq (ts : Four Packed) (vs : Four Node20) (i : Nat) :
    digests (nextState ts vs i) = ts.zipWith (fun t v ↦ chainStep t v i) vs := by
  let blocks := ts.zipWith (fun t v ↦ chainBlock t i v) vs
  change (permute4 blocks).map digestNode = _
  rw [permute4_eq]
  simp only [blocks, Four.map, Four.zipWith, chainStep]

private theorem continue4_eq (ts : Four Packed) (w : Wide) (i count : Nat) :
    continue4 ts w i count =
      ts.zipWith (fun t v ↦ (List.range' i count).foldl (chainStep t) v) (digests w) := by
  induction count generalizing w i with
  | zero => rfl
  | succ n ih =>
    rw [continue4, ih, nextState_eq, List.range'_succ]
    rfl

theorem stepHigh_or (a b : Nat) : stepHigh (a ||| b) = stepHigh a ||| stepHigh b := by
  simp only [stepHigh, Nat.toUInt32, UInt32.ofNat_or]
  rw [UInt32.shiftRight_or, UInt32.shiftRight_or, UInt32.toUInt8_or, UInt32.toUInt8_or,
    UInt8.toUInt64_or, UInt8.toUInt64_or, UInt64.shiftLeft_or, UInt64.shiftLeft_or]
  generalize (UInt32.ofNat a >>> 24).toUInt8.toUInt64 <<< 48 = p
  generalize (UInt32.ofNat b >>> 24).toUInt8.toUInt64 <<< 48 = q
  generalize (UInt32.ofNat a >>> 16).toUInt8.toUInt64 <<< 56 = r
  generalize (UInt32.ofNat b >>> 16).toUInt8.toUInt64 <<< 56 = t
  ac_rfl

theorem stepLow_or (a b : Nat) : stepLow (a ||| b) = stepLow a ||| stepLow b := by
  simp only [stepLow, Nat.toUInt32, UInt32.ofNat_or]
  rw [UInt32.shiftRight_or, UInt32.toUInt8_or, UInt32.toUInt8_or,
    UInt8.toUInt64_or, UInt8.toUInt64_or, UInt64.shiftLeft_or]
  ac_rfl

theorem run_eq (ts : Four Packed) (vs : Four Node20) (start count : Nat) :
    run ts vs start count =
      ts.zipWith (fun t v ↦ (List.range' start count).foldl (chainStep t) v) vs := by
  cases count with
  | zero => rfl
  | succ n =>
    rw [run, continue4_eq, nextState_eq, List.range'_succ]
    rfl

end FastKeccak.Chain20
