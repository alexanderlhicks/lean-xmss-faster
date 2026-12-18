module

public import Fast.VerifyPath
public import Proof.Fast.Wots
public import Proof.Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

private theorem climbStep_eq (P : Bytes) (value sibling : Node) (e z : Nat) (hp : P.length = N) :
    writeNode (if e / 2 ^ z % 2 = 0 then
        parentHash (singleInit (treePrefix P).toArray) (z + 1) (e / 2 ^ (z + 1)) value sibling
      else parentHash (singleInit (treePrefix P).toArray) (z + 1) (e / 2 ^ (z + 1)) sibling value) =
      Gen.treeNode (M := Id) keccak P (z + 1) (e / 2 ^ (z + 1))
        (if e / 2 ^ z % 2 = 0 then writeNode value ++ writeNode sibling
         else writeNode sibling ++ writeNode value) := by
  split
  · exact treeParent_eq P _ _ value sibling hp
  · exact treeParent_eq P _ _ sibling value hp

private theorem climbFold_eq (P : Bytes) (e : Nat) (hp : P.length = N)
    (steps : List (Node × Nat)) (value : Node) :
    writeNode (steps.foldl (fun node (sibling, z) ↦
        let index := e / 2 ^ (z + 1)
        if e / 2 ^ z % 2 = 0 then
          parentHash (singleInit (treePrefix P).toArray) (z + 1) index node sibling
        else parentHash (singleInit (treePrefix P).toArray) (z + 1) index sibling node) value) =
      (steps.map (Prod.map writeNode id)).foldlM (m := Id) (fun value (sibling, z) ↦
        Gen.treeNode keccak P (z + 1) (e / 2 ^ (z + 1))
          (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) (writeNode value) := by
  induction steps generalizing value with
  | nil => rfl
  | cons entry steps ih =>
    rcases entry with ⟨sibling, z⟩
    rw [List.foldl_cons, List.map_cons, List.foldlM_cons, ih]
    dsimp only [Prod.map, id]
    rw [climbStep_eq _ _ _ _ _ hp]
    rfl

/-- The packed climb is the reference climb over the path's 20-byte chunks. -/
theorem climbNodes_eq (P : Bytes) (value : Node) (e : Nat) (path : Bytes)
    (hp : P.length = N) (hs : path.length = H * N) :
    writeNode (climbNodes (verifyHeader P TREE 0) e value (readNodes H path)) =
      Gen.climb (M := Id) (Gen.treeNode keccak P) (writeNode value) e (chunks path N) := by
  unfold climbNodes Gen.climb
  rw [verifyHeader_eq, ← readNodes_eq _ _ hs, List.zipIdx_map]
  exact climbFold_eq P e hp _ value

end leanXMSS.Fast
