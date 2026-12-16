module

public import HashSigTools.Fast.Chain18
public import HashSigTools.Proof.Four

@[expose] public section

namespace FastKeccak.Chain18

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
