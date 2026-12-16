module

public import Fast.VerifyPath
public import Proof.Fast.Recover

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

theorem popNode_eq (data : Bytes) :
    popNode data = (readChainValue data, data.drop N) := by
  unfold popNode
  split <;> rfl

theorem popNodes_eq (n : Nat) (data : Bytes) :
    popNodes n data = (readNodes n data, data.drop (n * N)) := by
  induction n generalizing data with
  | zero => simp [popNodes, readNodes]
  | succ n ih =>
    simp only [popNodes, popNode_eq, ih, readNodes, List.drop_drop, Nat.succ_mul, Nat.add_comm]

theorem endpointsAndPath_eq (P : Bytes) (leaf : Nat) (sig : Bytes) (ds : List Nat) :
    endpointsAndPath P leaf (sig.drop N) ds =
      (endpoints P leaf (sig.drop N) ds, sig.drop (N + V * N)) := by
  simp only [endpointsAndPath, popNodes_eq, Recover.endpoints_eq, endpoints, List.drop_drop]

theorem climbLoop_eq (header : Packed) (e n z : Nat) (value : Node) (path : Bytes) :
    climbLoop header n z (e / 2 ^ z) value path =
      ((readNodes n path).zipIdx z).foldl (climbStep header e) value := by
  induction n generalizing z value path with
  | zero => rfl
  | succ n ih =>
    simp only [climbLoop, popNode_eq, readNodes, List.zipIdx_cons, List.foldl_cons]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, ih]
    rfl

end leanXMSS.Fast
