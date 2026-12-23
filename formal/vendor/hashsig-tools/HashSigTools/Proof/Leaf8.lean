module

public import HashSigTools.Fast.Leaf8
public import HashSigTools.Proof.Chain8

@[expose] public section

namespace FastKeccak.Leaf8

open HashSigTools Chain20

theorem lanes_short (data : List UInt8) (groups : Nat) (h : data.length < Keccak.rate) :
    ShakeChains.lanes data groups =
      ShakeChains.squeezeLanes ((groups * 80 - 1) / Keccak.rate) (permute (shakeBlock data)) := by
  rw [ShakeChains.lanes, Nat.div_eq_of_lt h, absorbWithPad]
  rfl

theorem groups_length (batch : Nat → Four Node20 → Four Node20)
    (start groups : Nat) (ws : List UInt64) :
    (ShakeChains.consume batch start groups ws).length % 4 = 0 := by
  induction start, groups, ws using ShakeChains.consume.induct batch with
  | case1 start n a b c d e f g h i j rest ih =>
    rw [ShakeChains.consume]
    simp only [List.length_cons]
    omega
  | case2 n start ws h =>
    rw [ShakeChains.consume.eq_2 _ _ _ _ h]
    rfl

def squeezeBlocks : (n : Nat) → Packed → Blocks n
  | 0, s => s
  | n + 1, s => (s, squeezeBlocks n (permute s))

theorem squeeze8_eq (n : Nat) (states : Eight Packed) :
    squeeze8 n states = states.map (squeezeBlocks n) := by
  induction n generalizing states with
  | zero => rfl
  | succ n ih =>
    rw [squeeze8, ih, Eight.permute8_eq]
    simp only [Eight.map, Eight.zipWith, Four.map, Four.zipWith, squeezeBlocks]

def absorbBlocks : (n : Nat) → Packed → Blocks n → Packed
  | 0, s, b => permute (xorRate s b)
  | n + 1, s, bs => absorbBlocks n (permute (xorRate s bs.1)) bs.2

set_option maxRecDepth 8192 in
theorem absorb8_eq (n : Nat) (states : Eight Packed) (bs : Eight (Blocks n)) :
    absorb8 n states bs = Eight.zipWith (absorbBlocks n) states bs := by
  induction n generalizing states with
  | zero =>
    rw [absorb8, Eight.permute8_eq]
    rfl
  | succ n ih =>
    rw [absorb8, ih, Eight.permute8_eq]
    rfl

def digestBlocks {n : Nat} (bs : Blocks n) : Node20 :=
  digestNode (absorbBlocks n (pack (Vector.replicate 25 0)) bs)

theorem compress8_eq {n : Nat} (bs : Eight (Blocks n)) :
    compress8 bs = bs.map digestBlocks := by
  simp only [compress8, absorb8_eq, Eight.map, Eight.zipWith, Four.map, Four.zipWith, digestBlocks]

theorem lane_permuteWide (w : Eight.Wide) (k : Nat) (hk : k < 8) :
    Eight.lane (Eight.permuteWide w) k = permute (Eight.lane w k) := by
  rw [Eight.permuteWide_eq, Eight.lift, Eight.lane_interleave _ _ hk, Eight.get_map]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem lastNodes_lane (w : Eight.Wide) (k : Nat) (hk : k < 8) :
    (Chain8.lastNodes w).get k = digestNode (Eight.lane w k) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem ofLanes_get (f : Nat → Node20) (k : Nat) (hk : k < 8) :
    (Chain8.Nodes8.ofLanes f).get k = f k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

end FastKeccak.Leaf8
