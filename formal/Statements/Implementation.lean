module

public import Proof.Spec.Forward
public import Proof.Spec.ForwardQueries
public import Proof.Fast.SigningBlock
public import Proof.Fast.CachedVerify

@[expose] public section

/-! The native runner's operations against the permutation-oracle specification. -/

namespace leanXMSS.Implementation

open Spec OracleComp

theorem keygen_only_forward (seed : Bytes) :
    AllQueriesSatisfy (Spec.keygen seed) ForwardQueries.IsForward :=
  ForwardQueries.keygen seed

theorem sign_only_forward (key : SecretKey) (e : Nat) (m : Bytes) :
    AllQueriesSatisfy (Spec.sign key e m) ForwardQueries.IsForward :=
  ForwardQueries.sign key e m

theorem verify_only_forward (pk : Bytes) (e : Nat) (m sig : Bytes) :
    AllQueriesSatisfy (Spec.verify pk e m sig) ForwardQueries.IsForward :=
  ForwardQueries.verify pk e m sig

theorem verify_eq_reviewed (pk : Bytes) (e : Nat) (m sig : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.verify pk e m sig) =
      .ok (Fast.verify pk e m sig) := by
  rw [Fast.verify_eq]
  exact Forward.verify _ pk e m sig

theorem verifyBuffer_eq_reviewed (pk : Bytes) (e : Nat) (m : Bytes) (sig : ByteArray) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.verify pk e m sig.data.toList) =
      .ok (Fast.verifyBuffer pk e m sig) := by
  rw [Fast.verifyBuffer_eq]
  exact verify_eq_reviewed _ _ _ _

theorem verifyCached_eq_reviewed (x : Fast.Verification) (cache : Fast.PathCache) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Spec.verify x.pk x.index x.message x.signature.data.toList) =
      .ok (Fast.verifyCached x cache).1 := by
  rw [Fast.verifyCached_eq]
  exact verifyBuffer_eq_reviewed _ _ _ _

theorem verifyMany_eq_reviewed (xs : List Fast.Verification) :
    (xs.map fun x ↦ simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Spec.verify x.pk x.index x.message x.signature.data.toList)) =
      (Fast.verifyMany xs).map (fun b ↦ .ok b) := by
  rw [Fast.verifyMany_eq, List.map_map]
  simp only [verifyBuffer_eq_reviewed, Function.comp_def, Fast.Verification.verify]

theorem keygenWith_eq (count height cached : Nat) (seed : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.keygenWith keccak256 oracleShake count height cached seed) =
        .ok (Fast.keygenWith count height cached seed) := by
  rw [Fast.keygenWith_eq]
  exact Forward.keygenWith _ count height cached seed

/-- The `--parallel` runner generates keys with `keygenUsing true`, building the 32 subtrees
of each complete tree of height ten or more as separate tasks. -/
theorem keygenUsing_eq_reviewed (parallel : Bool) (count height cached : Nat) (seed : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.keygenWith keccak256 oracleShake count height cached seed) =
        .ok (Fast.keygenUsing parallel count height cached seed) := by
  rw [Fast.keygenUsing_eq]
  exact keygenWith_eq count height cached seed

theorem keygen_eq_reviewed (seed : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed) =
      .ok (Fast.keygen seed) :=
  keygenWith_eq (2 ^ H) H CACHED seed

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

theorem signTriesWith_eq_reviewed (limit cached height bound : Nat) (key : SecretKey) (e : Nat)
    (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.signTriesWith keccak256 oracleShake limit cached height bound key e message) =
        .ok (Fast.signTriesWith limit cached height bound key e message) := by
  rw [Fast.signTriesWith_eq]
  exact Forward.signTriesWith _ limit cached height bound key e message

/-- The `--cache-block` runner signs with `signCached`. Whatever block it retained, the
signature and attempt count are those of the reviewed bounded signing. -/
theorem signCached_eq_reviewed (previous : Option Fast.SigningBlock) (limit : Nat)
    (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.signTriesWith keccak256 oracleShake limit CACHED H (2 ^ H) key e message) =
        .ok (Fast.signCached previous limit key e message).1 := by
  rw [Fast.signCached_eq]
  exact signTriesWith_eq_reviewed limit CACHED H (2 ^ H) key e message

/-- The `--parallel` runner signs with `signCachedUsing true`, with a retained block under
`--cache-block` and without one otherwise. -/
theorem signCachedUsing_eq_reviewed (parallel : Bool) (previous : Option Fast.SigningBlock)
    (limit : Nat) (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.signTriesWith keccak256 oracleShake limit CACHED H (2 ^ H) key e message) =
        .ok (Fast.signCachedUsing parallel previous limit key e message).1 := by
  rw [Fast.signCachedUsing_eq]
  exact signTriesWith_eq_reviewed limit CACHED H (2 ^ H) key e message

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
