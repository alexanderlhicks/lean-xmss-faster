module

public import Proof.Spec.Forward
public import Proof.Fast.Driver

@[expose] public section

/-! The native runner's operations against the permutation-oracle specification. -/

namespace leanXMSS.Implementation

open Spec OracleComp

theorem verify_eq_reviewed (pk : Bytes) (e : Nat) (m sig : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.verify pk e m sig) =
      .ok (Fast.verify pk e m sig) := by
  rw [Fast.verify_eq]
  exact Forward.verify _ pk e m sig

theorem keygenWith_eq (count height cached : Nat) (seed : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600)
      (Gen.keygenWith keccak256 oracleShake count height cached seed) =
        .ok (Fast.keygenWith count height cached seed) := by
  rw [Fast.keygenWith_eq]
  exact Forward.keygenWith _ count height cached seed

theorem keygen_eq_reviewed (seed : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.keygen seed) =
      .ok (Fast.keygen seed) :=
  keygenWith_eq (2 ^ H) H CACHED seed

theorem sign_eq_reviewed (key : SecretKey) (e : Nat) (message : Bytes) :
    simulateQ (Forward.forwardOnly Keccak.keccakF1600) (Spec.sign key e message) =
      .ok (Fast.sign key e message) := by
  rw [Fast.sign_eq]
  exact Forward.sign _ key e message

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
