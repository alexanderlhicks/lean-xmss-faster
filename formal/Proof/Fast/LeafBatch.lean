module

public import Fast.LeafBatch
public import Proof.Fast.Wots

@[expose] public section

namespace leanXMSS.Fast.LeafBatch

open Spec FastKeccak

theorem run8_eq (P S : Bytes) (xs : Eight Nat) :
    run8 P S xs = xs.map (wotsPkNode P S) := rfl

theorem generate8_eq (P S : Bytes) (xs : List Nat) :
    generate8 P S xs = xs.map (wotsPkNode P S) := by
  induction xs using generate8.induct P S with
  | case1 a b c d e f g h rest ih => rw [generate8, run8_eq, ih]; rfl
  | case2 rest h => rw [generate8.eq_2 _ _ _ h]

theorem generate_eq (P S : Bytes) (first count : Nat) :
    generate P S first count = (List.range count).map fun j ↦ wotsPkNode P S (first + j) := by
  rw [generate, generate8_eq, List.range'_eq_map_range, List.map_map]
  rfl

end leanXMSS.Fast.LeafBatch
