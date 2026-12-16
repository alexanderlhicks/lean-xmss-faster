module

public import Fast.LeafBatch
public import Proof.Fast.Wots
public import HashSigTools.Proof.Leaf8

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak FastKeccak.Leaf8

private theorem squeeze_eq (n : Nat) (states : Four Packed) :
    squeeze n states = states.map (ShakeChains.squeezeLanes n) := by
  induction n generalizing states with
  | zero => rfl
  | succ n ih =>
    rw [squeeze, ih, permute4_eq]
    simp only [Four.map, Four.zipWith, ShakeChains.squeezeLanes]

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
  rw [Chain8.endpointWords_eq, ite_eq_left ⟨hh, groups_length _ _ _ _⟩]
  unfold Chain8.batch4 Chain8.templates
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Unfolding the fixed schedule checks every lane selection, chain address
and padding word against the list implementation for an arbitrary SHAKE state. -/
private theorem leafBlocks_eq (P : Bytes) (i : Nat) (s : Packed) :
    digestBlocks (leafBlocks P i (squeezeBlocks 9 s)) =
      digestWords (leafWords P i (ShakeChains.squeezeLanes 9 s)) := by
  rfl

private theorem short_leaf (P S : Bytes) (i : Nat) (hp : P.length = N)
    (h : (P ++ adrs WOTS_PRF i ++ S).length < Keccak.rate) :
    digestBlocks (leafBlocks P i
      (squeezeBlocks 9 (permute (shakeBlock (P ++ adrs WOTS_PRF i ++ S))))) = wotsPkNode P S i := by
  rw [leafBlocks_eq, ← leaf_eq P S i hp, lanes_short _ _ h]
  rfl

theorem run8_eq (P S : Bytes) (xs : Eight Nat) :
    run8 P S xs = xs.map (wotsPkNode P S) := by
  unfold run8
  split
  · rename_i hp
    dsimp only
    split
    · rename_i h
      rw [compress8_eq, squeeze8_eq, Eight.permute8_eq]
      simp only [Eight.map, Eight.zipWith, Four.map, Four.zipWith,
        short_leaf P S _ hp h.1.1, short_leaf P S _ hp h.1.2.1, short_leaf P S _ hp h.1.2.2.1,
        short_leaf P S _ hp h.1.2.2.2, short_leaf P S _ hp h.2.1, short_leaf P S _ hp h.2.2.1,
        short_leaf P S _ hp h.2.2.2.1, short_leaf P S _ hp h.2.2.2.2]
    · rw [run_eq, run_eq]
      rfl
  · rfl

theorem generate8_eq (P S : Bytes) (xs : List Nat) :
    generate8 P S xs = xs.map (wotsPkNode P S) := by
  induction xs using generate8.induct P S with
  | case1 a b c d e f g h rest ih => rw [generate8, run8_eq, ih]; rfl
  | case2 rest h =>
    rw [generate8.eq_2 _ _ _ h, mapInFours_eq _ _ (run_eq P S)]

theorem generate_eq (P S : Bytes) (first count : Nat) :
    generate P S first count = (List.range count).map fun j ↦ wotsPkNode P S (first + j) := by
  rw [generate, generate8_eq, List.range'_eq_map_range, List.map_map]
  rfl

end leanXMSS.Fast.LeafBatch
