module

public import Fast.LeafBatch
public import Proof.Fast.Wots
public import HashSigTools.Proof.Four

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak

private theorem squeeze_eq (n : Nat) (states : Four Packed) :
    squeeze n states = states.map (ShakeChains.squeezeLanes n) := by
  induction n generalizing states with
  | zero => rfl
  | succ n ih =>
    rw [squeeze, ih, permute4_eq]
    simp only [Four.map, Four.zipWith, ShakeChains.squeezeLanes]

private theorem lanes_short (data : Bytes) (groups : Nat) (h : data.length < Keccak.rate) :
    ShakeChains.lanes data groups =
      ShakeChains.squeezeLanes ((groups * 72 - 1) / Keccak.rate) (permute (shakeBlock data)) := by
  rw [ShakeChains.lanes, Nat.div_eq_of_lt h, absorbWithPad]
  rfl

private theorem lanes_eq (xs : Four Bytes) (groups : Nat) :
    lanes xs groups = xs.map fun data ↦ ShakeChains.lanes data groups := by
  unfold lanes
  split
  · rename_i h
    rw [squeeze_eq, permute4_eq]
    simp only [Four.map, lanes_short _ _ h.1, lanes_short _ _ h.2.1,
      lanes_short _ _ h.2.2.1, lanes_short _ _ h.2.2.2]
  · rfl

private theorem full_eq (s : Packed) (ws : Words) (v : Packed × Words)
    (h : popBlock false ws = some v) :
    Compression.absorbWords s ws =
      Compression.absorbWords (permute (xorRate s v.1)) v.2 := by
  unfold popBlock at h
  split at h <;> try contradiction
  · cases h
    rw [Compression.absorbWords]

private theorem final_eq (s : Packed) (ws : Words) (v : Packed × Words)
    (h : popBlock true ws = some v) :
    Compression.absorbWords s ws = permute (xorRate s v.1) := by
  unfold popBlock at h
  split at h <;> try contradiction
  · cases h
    rfl

private theorem absorb_eq (n : Nat) (states : Four Packed) (ws : Four Words) :
    absorb n states ws = Four.zipWith Compression.absorbWords states ws := by
  induction n generalizing states ws with
  | zero =>
    rw [absorb.eq_def]
    dsimp only [Four.map]
    split
    · rename_i a b c d ha hb hc hd
      simp only [permute4_eq, Four.map, Four.zipWith, final_eq _ _ _ ha,
        final_eq _ _ _ hb, final_eq _ _ _ hc, final_eq _ _ _ hd]
    · rfl
  | succ n ih =>
    rw [absorb.eq_def]
    dsimp only [Four.map]
    split
    · rename_i a b c d ha hb hc hd
      simp only [ih, permute4_eq, Four.map, Four.zipWith, full_eq _ _ _ ha,
        full_eq _ _ _ hb, full_eq _ _ _ hc, full_eq _ _ _ hd]
    · rfl

private theorem endpointWords_eq (batch : Nat → Four Node → Four Node)
    (start groups : Nat) (ws : Words) :
    endpointWords batch start groups ws =
      Compression.groupWords (ShakeChains.consume batch start groups ws) ∧
    (ShakeChains.consume batch start groups ws).length % 4 = 0 := by
  induction start, groups, ws using ShakeChains.consume.induct batch with
  | case1 start n a b c d e f g h i rest ih =>
    rw [endpointWords, ShakeChains.consume, Compression.groupWords, ih.1]
    refine ⟨rfl, ?_⟩
    simp only [List.length_cons]
    omega
  | case2 n start ws h =>
    rw [ShakeChains.consume.eq_2 _ _ _ _ h, endpointWords.eq_2 _ _ _ _ h]
    exact ⟨rfl, rfl⟩

private def digestWords (ws : Words) : Node :=
  digestNode (Compression.absorbWords (pack (Vector.replicate 25 0)) ws)

private theorem compress4_eq (ws : Four Words) :
    compress4 ws = ws.map digestWords := by
  simp only [compress4, absorb_eq, Four.map, Four.zipWith, digestWords]

private theorem leaf_eq (P S : Bytes) (i : Nat) (hp : P.length = N) :
    digestWords (leafWords P i (ShakeChains.lanes (P ++ adrs WOTS_PRF i ++ S) (V / 4))) =
      wotsPkNode P S i := by
  have hh : (P ++ adrs WOTS_PK i).length = 40 := by simp [hp, adrs, be_length, N]
  unfold wotsPkNode
  rw [ite_eq_left hp]
  unfold leafWords compress Compression.digest ShakeChains.endpoints
  dsimp only
  rw [(endpointWords_eq _ _ _ _).1, ite_eq_left ⟨hh, (endpointWords_eq _ _ _ _).2⟩]
  unfold digestWords
  generalize Compression.absorbWords _ _ = state
  rfl

theorem run_eq (P S : Bytes) (xs : Four Nat) :
    run P S xs = xs.map (wotsPkNode P S) := by
  unfold run
  split
  · rename_i hp
    simp only [compress4_eq, lanes_eq, Four.map, Four.zipWith, leaf_eq _ _ _ hp]
  · rfl

theorem generate_eq (P S : Bytes) (first count : Nat) :
    generate P S first count = (List.range count).map fun j ↦ wotsPkNode P S (first + j) := by
  rw [generate, mapInFours_eq _ _ (run_eq P S), List.range'_eq_map_range, List.map_map]
  rfl

end leanXMSS.Fast.LeafBatch
