module

public import HashSigTools.Fast.Chain8
public import HashSigTools.Proof.Eight
public import HashSigTools.Proof.Chain18

@[expose] public section

namespace FastKeccak.Chain8

open Chain18

private theorem nextState_eq (ts : Eight Packed) (vs : Eight Node18) (i : Nat) :
    digests (nextState (Eight.interleave ts) vs i) = ts.zipWith (fun t v ↦ chainStep t v i) vs := by
  let blocks := ts.zipWith (fun t v ↦ chainBlock t i v) vs
  change (Eight.permute8 blocks).map digestNode = _
  rw [Eight.permute8_eq]
  simp only [blocks, Eight.map, Eight.zipWith, Four.map, Four.zipWith, chainStep]

private theorem continue8_eq (ts : Eight Packed) (w : Eight.Wide) (i count : Nat) :
    continue8 (Eight.interleave ts) w i count =
      ts.zipWith (fun t v ↦ (List.range' i count).foldl (chainStep t) v) (digests w) := by
  induction count generalizing w i with
  | zero => rfl
  | succ n ih =>
    rw [continue8, ih, nextState_eq, List.range'_succ]
    rfl

theorem run_eq (ts : Eight Packed) (vs : Eight Node18) (start count : Nat) :
    run ts vs start count =
      ts.zipWith (fun t v ↦ (List.range' start count).foldl (chainStep t) v) vs := by
  cases count with
  | zero => rfl
  | succ n =>
    rw [run, continue8_eq, nextState_eq, List.range'_succ]
    rfl

theorem batch8_eq (t : Nat → Packed) (steps j : Nat) (xs : Eight Node18) :
    batch8 t steps j xs =
      ⟨batch4 t steps j xs.lo, batch4 t steps (j + 4) xs.hi⟩ := by
  unfold batch8
  split
  · simp only [batch4, run_eq, Chain18.run_eq, Eight.zipWith]
  · rfl

theorem consume_eq {α : Type}
    (four : Nat → Four Node18 → Four Node18) (eight : Nat → Eight Node18 → Eight Node18)
    (emit : Four Node18 → List α → List α) (finish : List Node18 → List α)
    (he : ∀ j xs, eight j xs = ⟨four j xs.lo, four (j + 4) xs.hi⟩)
    (hf : ∀ xs rest, emit xs (finish rest) = finish (prepend xs rest))
    (start n : Nat) (ws : List UInt64) :
    consume four eight emit finish start n ws = finish (ShakeChains.consume four start n ws) := by
  induction start, n, ws using consume.induct eight with
  | case1 =>
    rw [consume, ShakeChains.consume, ShakeChains.consume]
    rename_i ih
    rw [ih, hf, hf, he]
    rfl
  | case2 => rw [consume] <;> assumption

theorem endpoints_eq (t : Nat → Packed) (steps groups : Nat) (data : List UInt8) :
    endpoints t steps groups data = ShakeChains.endpoints t steps groups data :=
  consume_eq _ _ _ id (batch8_eq t steps) (fun _ _ ↦ rfl) _ _ _

theorem endpointWords_eq (t : Nat → Packed) (steps groups : Nat) (ws : List UInt64) :
    endpointWords t steps groups ws =
      Compression.groupWords (ShakeChains.consume (batch4 t steps) 0 groups ws) :=
  consume_eq _ _ _ Compression.groupWords (batch8_eq t steps) (fun _ _ ↦ rfl) _ _ _

end FastKeccak.Chain8
