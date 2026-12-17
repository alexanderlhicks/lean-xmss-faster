module

public import Fast.MixedRecover
public import Proof.Fast.Driver

@[expose] public section

namespace leanXMSS.Fast.MixedRecover

open FastKeccak Recover

private theorem joined_chain (header : Packed) (start stop : Nat) (x : Input)
    (hs : start ≤ stop) (ht : stop ≤ 3) :
    single header stop (chainNodesWith header x.2 x.1 (List.range' start (stop - start)), x.2)
      = single header start x := by
  unfold single chainNodesWith
  dsimp only
  rw [← List.foldl_append, show 3 - start = stop - start + (3 - stop) by omega,
    ← List.range'_append_1, Nat.add_sub_of_le hs]

private theorem prefixFour_eq (header : Packed) (start stop : Nat) (xs : Four Input) :
    prefixFour header start stop xs = xs.map fun x ↦
      chainNodesWith header x.2 x.1 (List.range' start (stop - start)) := by
  unfold prefixFour
  rw [Chain18.run_eq]
  rfl

theorem joinChains_eq (header : Packed) (start stop : Nat) (ys : List Input) (k : Nat)
    (xs : List Input) (hs : start ≤ stop) (ht : stop ≤ 3) :
    joinChains header start stop ys k xs = (run header start xs, run header stop ys) := by
  unfold joinChains
  split
  all_goals
    simp only [prefixFour_eq, Four.map, run_eq, List.map_cons, joined_chain _ _ _ _ hs ht] <;> rfl

theorem mixed_eq (header : Packed) (zero one two : List Input) :
    mixed header zero one two = separate header zero one two := by
  unfold mixed
  dsimp only
  split
  · unfold mixPrefix
    simp only [joinChains_eq header 0 1 _ _ _ (by decide) (by decide),
      joinChains_eq header 0 2 _ _ _ (by decide) (by decide)]
    split
    · rfl
    · split <;> rfl
  · rfl

open Spec

theorem recovered_eq {α : Type} (pop : α → Node × α) (P : Bytes) (index : Nat)
    (data : α) (ds : List Nat) :
    recovered pop P index data ds = VerifyCompression.recovered pop P index data ds := by
  simp only [recovered, mixed_eq, separate, VerifyCompression.recovered, VerifyCompression.fromGroups]

theorem verify_eq (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) :
    verify pk e m sig = verifyBuffer pk e m sig := by
  have he : @recovered Nat = @VerifyCompression.recovered Nat := by
    funext pop P index data ds
    exact recovered_eq pop P index data ds
  unfold verify
  rw [he, verifyBuffer_split_eq, verifyBufferPrepared_eq]

end leanXMSS.Fast.MixedRecover
