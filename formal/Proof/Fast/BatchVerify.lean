module

public import Fast.BatchVerify
public import Proof.Fast.Driver
public import HashSigTools.Proof.Tree8

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

namespace BatchVerify

theorem prepare_eq (x : Verification) : (prepare x).any finish = x.verify := by
  unfold prepare Verification.verify
  rw [verifyHeaders_eq, verifyBuffer_headers_eq]
  unfold verifyPacked verifyWithKey verifyAfterDigest verifyRequest
  split
  · rfl
  · dsimp only
    split <;> rfl

/-- At height z each lane has consumed z siblings and z low index bits. -/
def scalar (n z : Nat) (x : Path) (v : Node) : Node :=
  climbLoop (Signature.pop x.signature) x.header n z (x.index / 2 ^ z) v (x.offset + z * N)

theorem scalar_succ (n z : Nat) (x : Path) (v : Node) :
    scalar (n + 1) z x v =
      scalar n (z + 1) x (digestNode (permute (block z x v))) := by
  unfold scalar
  rw [climbLoop]
  simp only [Signature.pop, block, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← Nat.pow_succ, Nat.succ_mul, Nat.add_assoc]
  split <;> rfl

theorem loop_eq (xs : Eight Path) (n z : Nat) (vs : Eight Node) :
    loop xs n z vs = xs.zipWith (scalar n z) vs := by
  induction n generalizing z vs with
  | zero => rfl
  | succ n ih =>
    rw [loop, ih, Tree8.hash_eq]
    simp only [Eight.zipWith, Four.zipWith, Eight.map, Four.map, scalar_succ]

theorem finish8_eq (xs : Eight Path) : finish8 xs = xs.map finish := by
  rw [finish8, loop_eq, VerifyCompression.digest8_eq]
  simp only [Eight.zipWith, Four.zipWith, Eight.map, Four.map, finish, scalar, climbBuffer_eq, climbPath_eq,
    Nat.pow_zero, Nat.div_one, Nat.zero_mul, Nat.add_zero]

theorem batch_eq (xs : Eight (Option Path)) : batch xs = xs.map (·.any finish) := by
  unfold batch
  split
  · rw [finish8_eq]
    rfl
  · rfl

theorem run_eq (xs : List Verification) (acc : List Bool) :
    run xs acc = acc.reverse ++ xs.map Verification.verify := by
  induction xs, acc using run.induct with
  | case1 a b c d e f g h rest acc group out ih =>
    rw [run, ih]
    dsimp only [out, group]
    rw [batch_eq]
    simp only [Eight.map, Four.map, prepare_eq, List.map_cons, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append]
  | case2 rest acc h => rw [run.eq_2 _ _ h, List.reverseAux_eq]

end BatchVerify

theorem verifyMany_eq (xs : List Verification) : verifyMany xs = xs.map Verification.verify := by
  rw [verifyMany, BatchVerify.run_eq]
  rfl

end leanXMSS.Fast
