module

public import HashSigTools.Fast.Squeeze8
public import HashSigTools.Proof.Leaf8

@[expose] public section

namespace FastKeccak.Squeeze8

open FastKeccak Chain8

theorem rows4_lane (b0 : Eight.Wide) (rest : List Nodes8) (k : Nat) (hk : k < 8) :
    (rows4 b0 rest).map (·.get k) = nodes4 (Eight.lane b0 k) (rest.map (·.get k)) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem rows17_lane (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Eight.Wide) (rest : List Nodes8)
    (k : Nat) (hk : k < 8) :
    (rows17 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 rest).map (·.get k) =
      nodes17 (Eight.lane b0 k) (Eight.lane b1 k) (Eight.lane b2 k) (Eight.lane b3 k)
        (Eight.lane b4 k) (Eight.lane b5 k) (Eight.lane b6 k) (Eight.lane b7 k) (Eight.lane b8 k)
        (Eight.lane b9 k) (rest.map (·.get k)) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

end FastKeccak.Squeeze8
