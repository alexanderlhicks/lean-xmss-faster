module

public import Proof.Spec.Forward
public import Proof.Spec.ForwardQueries
public import Proof.Fast.SigningBlock
public import Proof.Fast.BatchVerify

@[expose] public section

/-! The native runner's operations against the permutation-oracle specification. -/

namespace leanXMSS.Implementation

open Spec OracleComp

theorem keygen_only_forward (seed : Bytes) (b : Nat) :
    AllQueriesSatisfy (Spec.keygen seed b) ForwardQueries.IsForward :=
  ForwardQueries.keygen seed b

theorem sign_only_forward (key : SecretKey) (e : Nat) (m : Bytes) :
    AllQueriesSatisfy (Spec.sign key e m) ForwardQueries.IsForward :=
  ForwardQueries.sign key e m

theorem verify_only_forward (pk m sig : Bytes) :
    AllQueriesSatisfy (Spec.verify pk m sig) ForwardQueries.IsForward :=
  ForwardQueries.verify pk m sig

theorem verify_eq_reviewed (pk m sig : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.verify pk m sig) =
      .ok (Fast.verify pk m sig) := by
  rw [Fast.verify_eq]
  exact Forward.verify _ pk m sig

theorem verifyBuffer_eq_reviewed (pk m : Bytes) (sig : ByteArray) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.verify pk m sig.data.toList) =
      .ok (Fast.verifyBuffer pk m sig) := by
  rw [Fast.verifyBuffer_eq]
  exact Forward.verify _ pk m sig.data.toList

theorem verifyMany_eq_reviewed (xs : List Fast.Verification) :
    (xs.map fun x ↦ simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Spec.verify x.pk x.message x.signature.data.toList)) =
      (Fast.verifyMany xs).map (fun b ↦ .ok b) := by
  rw [Fast.verifyMany_eq, List.map_map]
  simp only [verifyBuffer_eq_reviewed, Function.comp_def, Fast.Verification.verify]

theorem keygen_eq_reviewed (seed : Bytes) (b : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed b) =
      .ok (Fast.keygen seed b) := by
  rw [Fast.keygen_eq]
  exact Forward.keygen _ seed b

/-- The `--parallel` runner generates keys with `keygenUsing true`, building the 32 subtrees
of each complete tree of height ten or more as separate tasks. -/
theorem keygenUsing_eq_reviewed (parallel : Bool) (seed : Bytes) (b : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed b) =
      .ok (Fast.keygenUsing parallel seed b) := by
  rw [Fast.keygenUsing_eq]
  exact keygen_eq_reviewed seed b

theorem sign_eq_reviewed (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.sign key e message) =
      .ok (Fast.sign key e message) := by
  rw [Fast.sign_eq]
  exact Forward.sign _ key e message

theorem randomizerTries_eq_reviewed (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.randomizerTries keccak256 P root e m base limit start) =
        .ok (Fast.randomizerTries P root e m base limit start) := by
  rw [Fast.randomizerTries_eq]
  exact Forward.randomizerTries _ P root e m base limit start

/-- The `--parallel` runner answers `randomizerTries` with `randomizerTriesUsing true`, which
searches up to 32 adjacent counter ranges as separate tasks and keeps the earliest hit. -/
theorem randomizerTriesUsing_eq_reviewed (parallel : Bool) (P root : Bytes) (e : Nat) (m : Bytes)
    (base limit start : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.randomizerTries keccak256 P root e m base limit start) =
        .ok (Fast.randomizerTriesUsing parallel P root e m base limit start) := by
  rw [Fast.ParallelSearch.randomizerTriesUsing_eq]
  exact randomizerTries_eq_reviewed P root e m base limit start

/-- Signing with an attempt budget: `limit = ATTEMPTS` is the specification's `signTries`. -/
theorem signTriesWith_eq_reviewed (limit : Nat) (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.signTriesWith keccak256 oracleShake limit CACHED H (2 ^ key.b) key e message) =
        .ok (Fast.signTriesWith limit key e message) := by
  rw [Fast.signTriesWith_eq]
  exact Forward.signTriesWith _ limit key e message

/-- The `--cache-block` runner signs with `signCached`. Whatever block it retained, the
signature and attempt count are those of the reviewed bounded signing. -/
theorem signCached_eq_reviewed (previous : Option Fast.SigningBlock) (limit : Nat)
    (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.signTriesWith keccak256 oracleShake limit CACHED H (2 ^ key.b) key e message) =
        .ok (Fast.signCached previous limit key e message).1 := by
  rw [Fast.signCached_eq]
  exact signTriesWith_eq_reviewed limit key e message

/-- The `--parallel` runner signs with `signCachedUsing true`, with a retained block under
`--cache-block` and without one otherwise. -/
theorem signCachedUsing_eq_reviewed (parallel : Bool) (previous : Option Fast.SigningBlock)
    (limit : Nat) (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.signTriesWith keccak256 oracleShake limit CACHED H (2 ^ key.b) key e message) =
        .ok (Fast.signCachedUsing parallel previous limit key e message).1 := by
  rw [Fast.signCachedUsing_eq]
  exact signTriesWith_eq_reviewed limit key e message

/-- The runner's `sign`, in every cache and parallel mode: it signs with the full attempt budget
and drops the attempt count. This is the reviewed signer. -/
theorem runner_sign_eq_reviewed (parallel : Bool) (previous : Option Fast.SigningBlock)
    (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.sign key e message) =
      .ok (Fast.signCachedUsing parallel previous ATTEMPTS key e message).1.1 := by
  have h : Spec.sign key e message = Prod.fst <$>
      Gen.signTriesWith keccak256 oracleShake ATTEMPTS CACHED H (2 ^ key.b) key e message :=
    Gen.sign_eq key e message
  rw [h, simulateQ_map, signCachedUsing_eq_reviewed parallel previous]
  rfl

theorem keccak_eq_reviewed (data : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keccak256 data) =
      .ok (Fast.keccak data) := by
  rw [Fast.keccak_eq]
  exact Forward.lifts_keccak256 _ data

theorem shake_eq_reviewed (data : Bytes) (length : Nat) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.shake256 data length) =
      .ok (Fast.shake data length) := by
  rw [Fast.shake_eq]
  exact Forward.lifts_shake256 _ data length

end leanXMSS.Implementation
