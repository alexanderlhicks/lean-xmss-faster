module

public import HashSigTools.Fast.ShakeChains
public import HashSigTools.Proof.Chain20
public import HashSigTools.Proof.Shake

@[expose] public section

namespace FastKeccak.ShakeChains

open HashSigTools Compression

private theorem byteCases (i : Nat) (h : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

set_option maxHeartbeats 10000000 in
private theorem unpackFour_eq (a b c d e f g h i j : UInt64) :
    let vs := unpackFour a b c d e f g h i j
    writeNode vs.a ++ writeNode vs.b ++ writeNode vs.c ++ writeNode vs.d =
      [a, b, c, d, e, f, g, h, i, j].flatMap wordBytes := by
  simp [unpackFour, writeNode, wordBytes]
  repeat' apply And.intro
  all_goals
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rcases byteCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

set_option maxRecDepth 8192 in
private theorem prependLanes_eq (s : Packed) (rest : List UInt64) :
    (prependLanes s rest).flatMap wordBytes = prependRate s (rest.flatMap wordBytes) := rfl

private theorem squeezeLanes_eq (n : Nat) (s : Packed) :
    (squeezeLanes n s).flatMap wordBytes = squeezePacked n s := by
  induction n generalizing s with
  | zero => rw [squeezeLanes, prependLanes_eq, squeezePacked]; rfl
  | succ n ih => rw [squeezeLanes, prependLanes_eq, ih, squeezePacked]

private theorem squeezeLanes_length (n : Nat) (s : Packed) :
    (squeezeLanes n s).length = 17 * (n + 1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [squeezeLanes, prependLanes, List.length_cons, ih]; omega

/-- The identity batch exposes the starting nodes for the refinement proof. -/
def starts (data : List UInt8) (groups : Nat) : List Node20 :=
  consume (fun _ ↦ id) 0 groups (lanes data groups)

private theorem consume_bytes (start groups : Nat) (ws : List UInt64)
    (h : groups * 10 ≤ ws.length) :
    (consume (fun _ ↦ id) start groups ws).flatMap writeNode =
      (ws.flatMap wordBytes).take (groups * 80) := by
  induction groups generalizing start ws with
  | zero => simp [consume]
  | succ n ih =>
    match ws with
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at h
      omega
    | a :: b :: c :: d :: e :: f :: g :: j :: k :: l :: ws =>
      simp only [List.length_cons] at h
      let words := [a,b,c,d,e,f,g,j,k,l]
      have ht : (words.flatMap wordBytes).length = 80 := by
        simp [words, wordBytes]
      have ht' : n.succ * 80 = (words.flatMap wordBytes).length + n * 80 := by omega
      rw [consume]
      simp only [id, List.flatMap_cons, ih (start + 4) ws (by omega), ← List.append_assoc]
      rw [unpackFour_eq]
      change _ = ((words ++ ws).flatMap wordBytes).take _
      rw [List.flatMap_append, ht', List.take_length_add_append]

private theorem bytes_length (ws : List UInt64) :
    (ws.flatMap wordBytes).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      show (wordBytes w).length = 8 by rfl]
    omega

theorem starts_eq (data : List UInt8) (groups : Nat) :
    (starts data groups).flatMap writeNode = (shake256 data (groups * 80)).toList := by
  have enough : groups * 10 ≤ (lanes data groups).length := by
    rw [lanes, squeezeLanes_length, Keccak.rate]
    omega
  have len : groups * 80 ≤ ((lanes data groups).flatMap wordBytes).length := by
    rw [bytes_length]
    omega
  rw [starts, consume_bytes _ _ _ enough]
  unfold lanes at len ⊢
  rw [squeezeLanes_eq] at len ⊢
  simp only [shake256, Keccak.readPrefix, Vector.toList_mk, List.rightpad,
    List.length_take, Nat.min_eq_left len, Nat.sub_self, List.replicate_zero, List.append_nil]

private theorem consume_eq (template : Nat → Packed) (steps start groups : Nat) (ws : List UInt64) :
    consume (fun j nodes ↦ Chain20.run
      ⟨template j, template (j + 1), template (j + 2), template (j + 3)⟩ nodes 0 steps)
      start groups ws =
      ((consume (fun _ ↦ id) start groups ws).zipIdx start).map fun (v, i) ↦
        (List.range' 0 steps).foldl (Chain20.chainStep (template i)) v := by
  induction start, groups, ws using consume.induct (fun _ ↦ id) with
  | case1 start n a b c d e f g h i j rest ih =>
    rw [consume, consume, Chain20.run_eq, ih]
    rfl
  | case2 n start ws h =>
    rw [consume.eq_2 _ _ _ _ h, consume.eq_2 _ _ _ _ h]
    rfl

theorem endpoints_eq (template : Nat → Packed) (steps groups : Nat) (data : List UInt8) :
    endpoints template steps groups data =
      (starts data groups).zipIdx.map fun (v, i) ↦
        (List.range' 0 steps).foldl (Chain20.chainStep (template i)) v :=
  consume_eq template steps 0 groups _

end FastKeccak.ShakeChains
