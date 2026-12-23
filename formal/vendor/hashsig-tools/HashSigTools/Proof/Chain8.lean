module

public import HashSigTools.Fast.Chain8
public import HashSigTools.Proof.Eight
public import HashSigTools.Proof.Chain20

@[expose] public section

namespace FastKeccak.Chain8

open Chain20

private theorem nextState_eq (ts : Eight Packed) (vs : Eight Node20) (i : Nat) :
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

theorem run_eq (ts : Eight Packed) (vs : Eight Node20) (start count : Nat) :
    run ts vs start count =
      ts.zipWith (fun t v ↦ (List.range' start count).foldl (chainStep t) v) vs := by
  cases count with
  | zero => rfl
  | succ n =>
    rw [run, continue8_eq, nextState_eq, List.range'_succ]
    rfl

private theorem continueNodes_eq (ts : Eight.Wide) (w : Eight.Wide) (i count : Nat) :
    (continueNodes ts w i count).unpack = continue8 ts w i count := by
  induction count generalizing w i with
  | zero => rfl
  | succ n ih => rw [continueNodes, continue8, ih]

theorem runNodes_eq (ts : Eight.Wide) (x : Nodes8) (start count : Nat) :
    (runNodes ts x start count).unpack =
      (Eight.unpack ts).zipWith (fun t v ↦ (List.range' start count).foldl (chainStep t) v)
        x.unpack := by
  rw [← run_eq]
  cases count with
  | zero => rfl
  | succ n =>
    rw [runNodes, run, continueNodes_eq, Eight.interleave_unpack]

/-- Each lane runs its own chain. -/
theorem runNodes_lanes (ts : Eight.Wide) (x : Nodes8) (start count : Nat) :
    runNodes ts x start count = x.mapLanes fun k v ↦
      (List.range' start count).foldl (chainStep (Eight.lane ts k)) v := by
  rw [show runNodes ts x start count = Nodes8.ofEight (runNodes ts x start count).unpack from rfl,
    runNodes_eq]
  rfl

theorem batch8_eq (t : Nat → Packed) (steps j : Nat) (xs : Eight Node20) :
    batch8 t steps j xs =
      ⟨batch4 t steps j xs.lo, batch4 t steps (j + 4) xs.hi⟩ := by
  unfold batch8
  split
  · simp only [batch4, run_eq, Chain20.run_eq, Eight.zipWith]
  · rfl

theorem consume_eq {α : Type}
    (four : Nat → Four Node20 → Four Node20) (eight : Nat → Eight Node20 → Eight Node20)
    (emit : Four Node20 → List α → List α) (finish : List Node20 → List α)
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

end FastKeccak.Chain8
