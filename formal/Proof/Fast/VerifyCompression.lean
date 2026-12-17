module

public import Fast.VerifyCompression
public import Proof.Fast.LeafBatch
public import Proof.Fast.VerifyHeader
public import Proof.Fast.VerifyPath

@[expose] public section

namespace leanXMSS.Fast.VerifyCompression

open Spec FastKeccak FastKeccak.Leaf8

private theorem group (n : Nat) (xs : List Node) (h : xs.length = n + 8) :
    ∃ (g : Eight Node) (rest : List Node),
      xs = Chain8.prepend g.lo (Chain8.prepend g.hi rest) ∧ rest.length = n := by
  iterate 8
    cases xs
    · simp at h
    rename_i xs
  rename_i a b c d e f g i
  exact ⟨⟨⟨a, b, c, d⟩, ⟨e, f, g, i⟩⟩, xs, rfl, by simpa using h⟩

private def prepend (xs : Eight Node) (rest : List Node) : List Node :=
  Chain8.prepend xs.lo (Chain8.prepend xs.hi rest)

private theorem nineGroups (ends : List Node) (hn : ends.length = 72) :
    ∃ a b c d e f g i j, ends = prepend a (prepend b (prepend c (prepend d (prepend e
      (prepend f (prepend g (prepend i (prepend j [])))))))) := by
  obtain ⟨a, r, rfl, ha⟩ := group 64 ends hn
  obtain ⟨b, r, rfl, hb⟩ := group 56 r ha
  obtain ⟨c, r, rfl, hc⟩ := group 48 r hb
  obtain ⟨d, r, rfl, hd⟩ := group 40 r hc
  obtain ⟨e, r, rfl, he⟩ := group 32 r hd
  obtain ⟨f, r, rfl, hf⟩ := group 24 r he
  obtain ⟨g, r, rfl, hg⟩ := group 16 r hf
  obtain ⟨i, r, rfl, hi⟩ := group 8 r hg
  obtain ⟨j, r, rfl, hj⟩ := group 0 r hi
  rw [List.eq_nil_of_length_eq_zero hj]
  exact ⟨a, b, c, d, e, f, g, i, j, rfl⟩

private theorem takeNext_eq {β : Type} {ds : List Nat} {zero one two done : List Node}
    {v : Node} {vs : List Node} (h : Recover.merge ds zero one two done = v :: vs)
    (k : Node → List Nat → List Node → List Node → List Node → List Node → β) (result : β)
    (step : ∀ ds z o t u, Recover.merge ds z o t u = vs → k v ds z o t u = result) :
    takeNext (ds.headD 0) ds.tail zero one two done k = result := by
  cases ds with
  | nil =>
    simp only [Recover.merge] at h
    subst zero
    exact step [] vs one two done rfl
  | cons d ds =>
    match d with
    | 0 =>
      cases zero <;> simp only [Recover.merge, List.cons.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact step _ _ _ _ _ rfl
    | 1 =>
      cases one <;> simp only [Recover.merge, List.cons.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact step _ _ _ _ _ rfl
    | 2 =>
      cases two <;> simp only [Recover.merge, List.cons.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact step _ _ _ _ _ rfl
    | _ + 3 =>
      cases done <;> simp only [Recover.merge, List.cons.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact step _ _ _ _ _ rfl

theorem gatherWith_eq (digit : Nat → Nat) (pos n : Nat) (zero one two done : List Node)
    (a b c d e f g : Node) (header p0 p1 p2 p3 p4 p5 p6 p7 p8 : Packed) :
    gatherWith digit Nat.succ pos zero one two done a b c d e f g header p0 p1 p2 p3 p4 p5 p6 p7 p8 n =
      gather (digitsFrom digit pos n) zero one two done a b c d e f g header p0 p1 p2 p3 p4 p5 p6 p7 p8 n := by
  induction n generalizing pos zero one two done a b c d e f g p0 p1 p2 p3 p4 p5 p6 p7 p8 with
  | zero => rfl
  | succ n ih =>
    simp only [gather, gatherWith, digitsFrom, List.headD_cons, List.tail_cons, takeNext, ih]

/-- With no digits left, the zero group is already in signature order.
Use that case to separate the permutation of nodes from packing. -/
private theorem gather_eq (ds : List Nat) (zero one two done : List Node)
    (a b c d e f g : Node) (header p0 p1 p2 p3 p4 p5 p6 p7 p8 : Packed)
    (vs : List Node) (h : Recover.merge ds zero one two done = vs) :
    gatherWith (fun ds : List Nat ↦ ds.headD 0) List.tail ds zero one two done a b c d e f g header p0 p1 p2 p3 p4 p5 p6 p7 p8 vs.length =
      gatherWith (fun ds : List Nat ↦ ds.headD 0) List.tail [] vs [] [] [] a b c d e f g header p0 p1 p2 p3 p4 p5 p6 p7 p8 vs.length := by
  induction vs generalizing ds zero one two done a b c d e f g p0 p1 p2 p3 p4 p5 p6 p7 p8 with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons, gatherWith, gatherWith]
    apply takeNext_eq h
    intro ds z o t u he
    simp only [takeNext, List.headD_nil, List.tail_nil, List.headD_cons, List.tail_cons]
    split <;> apply ih <;> exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem blocks_eq (P : Bytes) (index : Nat) (s : Cursor) (hp : P.length = N)
    (hn : s.ends.length = V) :
    blocks (verifyHeader P WOTS_PK index) s = prepare P index s.ends := by
  unfold blocks blocksWith prepare
  rw [ite_eq_left ⟨hp, hn⟩]
  dsimp only
  rw [← hn, gather_eq (vs := s.ends)]
  case h => rfl
  generalize s.ends = ends at hn ⊢
  rw [hn]
  obtain ⟨a, b, c, d, e, f, g, i, j, rfl⟩ := nineGroups ends hn
  rfl

private theorem popNodes_length {α : Type} (pop : α → Node × α) (n : Nat) (data : α) :
    (popNodes pop n data).1.length = n := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih => simp only [popNodes, List.length_cons, ih]

theorem recoveredBuffer_eq (sig : ByteArray) (P : Bytes) (index offset : Nat) (ds : List Nat) :
    recoveredBuffer sig P index offset ds = recovered (Signature.pop sig) P index offset ds := by
  unfold recoveredBuffer recovered
  rw [Signature.readWots_eq]

theorem recovered_eq {α : Type} (pop : α → Node × α)
    (P : Bytes) (index : Nat) (data : α) (ds : List Nat) :
    recovered pop P index data ds =
      (prepare P index (endpointsAndPathWith pop P index data ds).1,
        (endpointsAndPathWith pop P index data ds).2) := by
  have hn : (endpointsAndPathWith pop P index data ds).1.length = V := by
    simp only [endpointsAndPathWith, readEndpoints_eq, recoverNodes_eq, List.length_map,
      List.length_zipIdx, popNodes_length]
  unfold recovered fromGroups
  dsimp only
  split
  · rename_i hp
    rw [blocks_eq P index _ hp]
    · rfl
    · exact hn
  · rename_i hp
    simp only [prepare, hp, false_and, ite_false]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem digest_prepare (P : Bytes) (index : Nat) (ends : List Node) :
    digest (prepare P index ends) = compress P index ends := by
  unfold prepare
  split
  · rename_i h
    obtain ⟨hp, hn⟩ := h
    have hh : (P ++ adrs WOTS_PK index).length = 40 := by simp [hp, adrs, be_length, N]
    rw [verifyHeader_pk P WOTS_PK index hp]
    unfold compress Compression.digest
    rw [ite_eq_left ⟨hh, by rw [hn]⟩]
    obtain ⟨a, b, c, d, e, f, g, i, j, rfl⟩ := nineGroups ends hn
    rfl
  · rfl

set_option maxRecDepth 8192 in
theorem digest8_eq (xs : Eight Input) : digest8 xs = xs.map digest := by
  unfold digest8
  split
  · rw [compress8_eq]
    rfl
  · rfl

end leanXMSS.Fast.VerifyCompression
