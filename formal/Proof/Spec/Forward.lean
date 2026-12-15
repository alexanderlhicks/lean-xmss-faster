module

public import Proof.Signing.Generic
public import Scheme.Core.Concrete

@[expose] public section

/-! The reviewed byte algorithms over a forward function. Unsupported queries return errors. -/

open OracleComp OracleSpec

namespace leanXMSS.Spec.Forward

open Model

def forwardOnly (f : KeccakState → KeccakState) :
    QueryImpl RandomPermutationOracles (Except String)
  | .inr (.forward x) => .ok (f x)
  | .inr (.inverse _) => .error "unexpected inverse query"
  | .inl _ => .error "unexpected coin query"

/-- The computation `x` of the model, its calls of `π` answered by `σ`, returns the value of `y`. -/
def Lifts (σ : KeccakState → KeccakState) {α : Type} (x : Perm α) (y : Id α) : Prop :=
  simulateQ (forwardOnly σ) x = pure (Id.run y)

section Lifts

variable {σ : KeccakState → KeccakState} {α β γ : Type}

/-- A value lifts to itself. -/
theorem Lifts.of_pure (a : α) : Lifts σ (Pure.pure a) (Pure.pure a) := by
  simp only [Lifts, simulateQ_pure]
  rfl

/-- A sequence lifts when its two parts do. -/
theorem Lifts.bind {x : Perm α} {y : Id α} {f : α → Perm β} {g : α → Id β}
    (hx : Lifts σ x y) (hf : ∀ a, Lifts σ (f a) (g a)) : Lifts σ (x >>= f) (y >>= g) := by
  unfold Lifts at *
  rw [simulateQ_bind, hx, pure_bind, hf]
  rfl

/-- The image of a lifted computation by a function. -/
theorem Lifts.map {x : Perm α} {y : Id α} (hx : Lifts σ x y) (f : α → β) :
    Lifts σ (f <$> x) (f <$> y) := by
  unfold Lifts at *
  rw [simulateQ_map, hx, map_pure]
  rfl

/-! ### The sponges -/

/-- A call `π x` returns `σ x`. -/
theorem Lifts.queryPermutation (x : KeccakState) :
    Lifts σ (queryPermutation x) (Pure.pure (σ x)) := by
  simp only [Lifts, Model.queryPermutation, simulateQ_spec_query]
  rfl

/-- Absorbing over a lifted permutation. -/
theorem Lifts.absorbWith {π : KeccakState → Perm KeccakState} {π' : KeccakState → Id KeccakState}
    (h : ∀ x, Lifts σ (π x) (π' x)) (first : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
      Lifts σ (Keccak.absorbWith π first n s d) (Keccak.absorbWith π' first n s d)
  | 0, _, _ => h _
  | n + 1, _, _ => (h _).bind fun _ ↦ Lifts.absorbWith h first n _ _

/-- Squeezing over a lifted permutation. -/
theorem Lifts.squeezeWith {π : KeccakState → Perm KeccakState} {π' : KeccakState → Id KeccakState}
    (h : ∀ x, Lifts σ (π x) (π' x)) : ∀ (more : ℕ) (s : KeccakState),
      Lifts σ (Keccak.squeezeWith π more s) (Keccak.squeezeWith π' more s)
  | 0, _ => Lifts.of_pure _
  | more + 1, _ => (h _).bind fun _ ↦ (Lifts.squeezeWith h more _).bind fun _ ↦ Lifts.of_pure _

/-- Keccak-256 over a lifted permutation. -/
theorem Lifts.keccak256With {π : KeccakState → Perm KeccakState}
    {π' : KeccakState → Id KeccakState} (h : ∀ x, Lifts σ (π x) (π' x)) (data : List UInt8) :
    Lifts σ (Keccak.keccak256With π data) (Keccak.keccak256With π' data) :=
  (Lifts.absorbWith h _ _ _ _).bind fun _ ↦ Lifts.of_pure _

/-- SHAKE256 over a lifted permutation. -/
theorem Lifts.shake256With {π : KeccakState → Perm KeccakState}
    {π' : KeccakState → Id KeccakState} (h : ∀ x, Lifts σ (π x) (π' x)) (data : List UInt8)
    (length : ℕ) :
    Lifts σ (Keccak.shake256With π data length) (Keccak.shake256With π' data length) :=
  (Lifts.absorbWith h _ _ _ _).bind fun _ ↦ (Lifts.squeezeWith h _ _).bind fun _ ↦ Lifts.of_pure _

end Lifts

section Scheme

variable (σ : KeccakState → KeccakState)

/-- Keccak-256 over `π` returns Keccak-256 over `σ`. -/
theorem lifts_keccak256 (data : Bytes) :
    Lifts σ (keccak256 data) (Ref.keccak σ data) :=
  (Lifts.keccak256With Lifts.queryPermutation data).map Keccak.digestBytes

/-- SHAKE256 over `π` returns SHAKE256 over `σ`. -/
theorem lifts_shake256 (data : Bytes) (length : ℕ) :
    Lifts σ (shake256 data length) (Ref.shake σ data length) :=
  (Lifts.shake256With Lifts.queryPermutation data length).map Vector.toList

open Gen in
private theorem liftingHashes :
    (fun d ↦ (simulateMap (forwardOnly σ)).app (keccak256 d)) =
        (fun d ↦ (pureMap (Except String)).app (Ref.keccak σ d)) ∧
    (fun d r ↦ (simulateMap (forwardOnly σ)).app (Gen.shake d r)) =
        (fun d r ↦ (pureMap (Except String)).app (Ref.shake σ d r.bytes)) := by
  constructor
  · funext d
    exact lifts_keccak256 σ d
  · funext d r
    exact lifts_shake256 σ d r.bytes

theorem keygenWith (count height cached : Nat) (S : Bytes) :
    simulateQ (forwardOnly σ) (Gen.keygenWith keccak256 Gen.shake count height cached S) =
      .ok (Ref.keygenWith σ count height cached S) := by
  change (Gen.simulateMap (forwardOnly σ)).app _ = (Gen.pureMap (Except String)).app _
  rw [Gen.MonadMap.keygenWith, (liftingHashes σ).1, (liftingHashes σ).2, ← Gen.MonadMap.keygenWith]

theorem keygen (S : Bytes) :
    simulateQ (forwardOnly σ) (Spec.keygen S) = .ok (Ref.keygen σ S) :=
  keygenWith σ (2 ^ H) H CACHED S

theorem sign (sk : SecretKey) (e : Nat) (m : Bytes) :
    simulateQ (forwardOnly σ) (Spec.sign sk e m) = .ok (Ref.sign σ sk e m) := by
  change (Gen.simulateMap (forwardOnly σ)).app
    (Gen.sign keccak256 Gen.shake sk e m) = (Gen.pureMap (Except String)).app _
  rw [Gen.MonadMap.sign, (liftingHashes σ).1, (liftingHashes σ).2, ← Gen.MonadMap.sign]

theorem randomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    simulateQ (forwardOnly σ) (Gen.randomizerTries keccak256 P root e m base limit start) =
      .ok (Ref.randomizerTries σ P root e m base limit start) := by
  change (Gen.simulateMap (forwardOnly σ)).app _ = (Gen.pureMap (Except String)).app _
  rw [Gen.MonadMap.randomizerTries, (liftingHashes σ).1, ← Gen.MonadMap.randomizerTries]

theorem signTriesWith (limit cached height bound : Nat) (sk : SecretKey) (e : Nat) (m : Bytes) :
    simulateQ (forwardOnly σ) (Gen.signTriesWith keccak256 oracleShake limit cached height bound sk e m) =
      .ok (Ref.signTriesWith σ limit cached height bound sk e m) := by
  change (Gen.simulateMap (forwardOnly σ)).app
    (Gen.signTriesWith keccak256 Gen.shake limit cached height bound sk e m) =
      (Gen.pureMap (Except String)).app _
  rw [Gen.MonadMap.signTriesWith, (liftingHashes σ).1, (liftingHashes σ).2, ← Gen.MonadMap.signTriesWith]

theorem verify (pk : Bytes) (e : Nat) (m sig : Bytes) :
    simulateQ (forwardOnly σ) (Spec.verify pk e m sig) = .ok (Ref.verify σ pk e m sig) := by
  rw [Gen.verify_eq]
  change (Gen.simulateMap (forwardOnly σ)).app _ = (Gen.pureMap (Except String)).app _
  rw [Gen.MonadMap.verify, (liftingHashes σ).1, ← Gen.MonadMap.verify]

end Scheme

end leanXMSS.Spec.Forward
