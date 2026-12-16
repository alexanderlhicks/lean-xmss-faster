module

public import HashSigTools.Fast.Chain18
public import HashSigTools.Proof.Four

@[expose] public section

namespace FastKeccak.Chain18

theorem addressWord_eq (x : Nat) :
    addressWord x = (x >>> 24).toUInt8.toUInt64 |||
      ((x >>> 16).toUInt8.toUInt64 <<< 8) |||
      ((x >>> 8).toUInt8.toUInt64 <<< 16) |||
      (x.toUInt8.toUInt64 <<< 24) := by
  have b (k : UInt32) (h : k = 8 ∨ k = 16 ∨ k = 24) :
      (x.toUInt32 >>> k).toUInt8 = (x >>> k.toNat).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rcases h with rfl | rfl | rfl <;>
      simp [Nat.toUInt32, Nat.toUInt8, Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat] <;> omega
  have b0 : x.toUInt32.toUInt8 = x.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt32, Nat.toUInt8] <;> omega
  simp only [addressWord, b 8 (by decide), b 16 (by decide), b 24 (by decide), b0]
  rfl

theorem counterLane_eq (step : Nat) :
    counterLane step =
    ((step >>> 24).toUInt8.toUInt64 <<< 32) |||
    ((step >>> 16).toUInt8.toUInt64 <<< 40) |||
    ((step >>> 8).toUInt8.toUInt64 <<< 48) |||
    (step.toUInt8.toUInt64 <<< 56) := by
  rw [counterLane, addressWord_eq]
  apply UInt64.toBitVec_inj.mp
  simp [UInt64.shiftLeft_or]

private theorem nextState_eq (ts : Four Packed) (vs : Four Node18) (i : Nat) :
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

theorem run_eq (ts : Four Packed) (vs : Four Node18) (start count : Nat) :
    run ts vs start count =
      ts.zipWith (fun t v ↦ (List.range' start count).foldl (chainStep t) v) vs := by
  cases count with
  | zero => rfl
  | succ n =>
    rw [run, continue4_eq, nextState_eq, List.range'_succ]
    rfl

end FastKeccak.Chain18
