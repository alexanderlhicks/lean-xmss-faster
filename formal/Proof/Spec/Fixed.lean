module

public import Model.RandomPermutationModel
public import Scheme.Shake

@[expose] public section

/-!
# Computations under a fixed permutation

A computation of the model that draws no coin returns one value under a fixed permutation `σ`:
`runFixed σ`, its run in `Id` (`π` answered by `σ`). `Fixed impl σ c` says that an implementation
`impl` of the model's oracles in `ProbComp` that answers `π` by `σ` returns that value with
certainty. `Fixed` holds of `π`'s calls and is closed under the monad's operations and the list
combinators.
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model

/-- The model's oracles in `Id` under a permutation: `π` and `π⁻¹` its values, a coin `0`. -/
def fixedImpl (σ : Equiv.Perm KeccakState) : QueryImpl RandomPermutationOracles Id
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.forward x) => pure (σ x)
  | .inr (.inverse y) => pure (σ.symm y)

/-- The value of a computation under a fixed permutation (its coins all `0`). -/
def runFixed (σ : Equiv.Perm KeccakState) {α : Type} (c : OracleComp RandomPermutationOracles α) :
    α :=
  Id.run (simulateQ (fixedImpl σ) c)

variable (σ : Equiv.Perm KeccakState)

@[simp] theorem runFixed_pure {α : Type} (a : α) :
    runFixed σ (pure a : OracleComp RandomPermutationOracles α) = a := by
  simp [runFixed]

@[simp] theorem runFixed_bind {α β : Type} (c : OracleComp RandomPermutationOracles α)
    (k : α → OracleComp RandomPermutationOracles β) :
    runFixed σ (c >>= k) = runFixed σ (k (runFixed σ c)) := by
  simp [runFixed]

@[simp] theorem runFixed_map {α β : Type} (f : α → β) (c : OracleComp RandomPermutationOracles α) :
    runFixed σ (f <$> c) = f (runFixed σ c) := by
  simp [runFixed]

@[simp] theorem runFixed_queryPermutation (x : KeccakState) :
    runFixed σ (queryPermutation x) = σ x := by
  simp [runFixed, queryPermutation, fixedImpl]

@[simp] theorem runFixed_ite {α : Type} (p : Prop) [Decidable p]
    (a b : OracleComp RandomPermutationOracles α) :
    runFixed σ (if p then a else b) = if p then runFixed σ a else runFixed σ b := by
  split <;> rfl

@[simp] theorem runFixed_mapM {α β : Type} (f : α → OracleComp RandomPermutationOracles β) :
    ∀ l : List α, runFixed σ (l.mapM f) = l.map fun a ↦ runFixed σ (f a)
  | [] => by simp
  | a :: l => by simp [List.mapM_cons, runFixed_mapM f l]

theorem runFixed_foldlM {α β : Type} (f : β → α → OracleComp RandomPermutationOracles β) :
    ∀ (l : List α) (b : β),
      runFixed σ (l.foldlM f b) = l.foldl (fun b a ↦ runFixed σ (f b a)) b
  | [], b => by simp
  | a :: l, b => by simp [List.foldlM_cons, runFixed_foldlM f l]

/-! ## `Id` -/

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

theorem id_map {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

/-! ## Certain values -/

variable (impl : QueryImpl RandomPermutationOracles ProbComp)

/-- `impl` returns `c`'s value under `σ` with certainty. -/
def Fixed {α : Type} (c : OracleComp RandomPermutationOracles α) : Prop :=
  simulateQ impl c = pure (runFixed σ c)

/-- `impl` answers `π` by `σ`. -/
def Answers : Prop := ∀ x, impl (.inr (.forward x)) = pure (σ x)

variable {σ impl}

theorem Fixed.pure {α : Type} (a : α) :
    Fixed σ impl (pure a : OracleComp RandomPermutationOracles α) := by
  simp [Fixed]

theorem Fixed.bind {α β : Type} {c : OracleComp RandomPermutationOracles α}
    {k : α → OracleComp RandomPermutationOracles β} (hc : Fixed σ impl c)
    (hk : ∀ a, Fixed σ impl (k a)) : Fixed σ impl (c >>= k) := by
  rw [Fixed, simulateQ_bind, hc, pure_bind, hk, runFixed_bind]

theorem Fixed.map {α β : Type} (f : α → β) {c : OracleComp RandomPermutationOracles α}
    (hc : Fixed σ impl c) : Fixed σ impl (f <$> c) := by
  rw [Fixed, simulateQ_map, hc, map_pure, runFixed_map]

theorem Fixed.query (h : Answers σ impl) (x : KeccakState) :
    Fixed σ impl (queryPermutation x) := by
  rw [Fixed, runFixed_queryPermutation, ← h x]
  simp [queryPermutation]

theorem Fixed.ite {α : Type} (p : Prop) [Decidable p] {a b : OracleComp RandomPermutationOracles α}
    (ha : p → Fixed σ impl a) (hb : ¬p → Fixed σ impl b) :
    Fixed σ impl (if p then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem Fixed.dite {α : Type} (p : Prop) [Decidable p] {a : p → OracleComp RandomPermutationOracles α}
    {b : ¬p → OracleComp RandomPermutationOracles α}
    (ha : ∀ hp, Fixed σ impl (a hp)) (hb : ∀ hp, Fixed σ impl (b hp)) :
    Fixed σ impl (if hp : p then a hp else b hp) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem Fixed.mapM {α β : Type} {f : α → OracleComp RandomPermutationOracles β} :
    ∀ {l : List α}, (∀ a ∈ l, Fixed σ impl (f a)) → Fixed σ impl (l.mapM f)
  | [], _ => by simpa using Fixed.pure (σ := σ) (impl := impl) ([] : List β)
  | a :: l, h => by
    rw [List.mapM_cons]
    exact .bind (h a (by simp)) fun b ↦ .bind (Fixed.mapM fun x hx ↦ h x (by simp [hx]))
      fun bs ↦ .pure _

theorem Fixed.foldlM {α β : Type} {f : β → α → OracleComp RandomPermutationOracles β} :
    ∀ {l : List α} (b : β), (∀ b, ∀ a ∈ l, Fixed σ impl (f b a)) → Fixed σ impl (l.foldlM f b)
  | [], b, _ => by simpa using Fixed.pure (σ := σ) (impl := impl) b
  | a :: l, b, h => by
    rw [List.foldlM_cons]
    exact .bind (h b a (by simp)) fun b' ↦ Fixed.foldlM b' fun b x hx ↦ h b x (by simp [hx])

/-! ## Keccak-256 over `π` -/

open Keccak

theorem fixed_absorbWith (h : Answers σ impl) (first : UInt8) :
    ∀ (k : ℕ) (state : KeccakState) (data : List UInt8),
      Fixed σ impl (absorbWith queryPermutation first k state data)
  | 0, _, _ => Fixed.query h _
  | k + 1, _, _ => .bind (Fixed.query h _) fun _ ↦ fixed_absorbWith h first k _ _

theorem fixed_keccak256With (h : Answers σ impl) (data : List UInt8) :
    Fixed σ impl (keccak256With queryPermutation data) :=
  .bind (fixed_absorbWith h _ _ _ _) fun _ ↦ .pure _

theorem runFixed_absorbWith (first : UInt8) :
    ∀ (k : ℕ) (state : KeccakState) (data : List UInt8),
      runFixed σ (absorbWith queryPermutation first k state data) =
        absorbWith (m := Id) (fun s ↦ σ s) first k state data
  | 0, state, data => by simp [absorbWith, absorbBlockWith]
  | k + 1, state, data => by
    simp only [absorbWith, absorbBlockWith, runFixed_bind, runFixed_queryPermutation]
    rw [runFixed_absorbWith first k]
    rfl

theorem runFixed_keccak256With (data : List UInt8) :
    runFixed σ (keccak256With queryPermutation data) =
      keccak256With (m := Id) (fun s ↦ σ s) data := by
  simp only [keccak256With, runFixed_bind, runFixed_pure, runFixed_absorbWith]
  rfl

/-! ## SHAKE256 over `π` -/

theorem fixed_squeezeWith (h : Answers σ impl) :
    ∀ (more : ℕ) (state : KeccakState), Fixed σ impl (squeezeWith queryPermutation more state)
  | 0, _ => .pure _
  | more + 1, _ => .bind (Fixed.query h _) fun _ ↦ .bind (fixed_squeezeWith h more _) fun _ ↦ .pure _

theorem fixed_shake256With (h : Answers σ impl) (data : List UInt8) (length : ℕ) :
    Fixed σ impl (shake256With queryPermutation data length) :=
  .bind (fixed_absorbWith h _ _ _ _) fun _ ↦ .bind (fixed_squeezeWith h _ _) fun _ ↦ .pure _

theorem runFixed_squeezeWith :
    ∀ (more : ℕ) (state : KeccakState),
      runFixed σ (squeezeWith queryPermutation more state) =
        squeezeWith (m := Id) (fun s ↦ σ s) more state
  | 0, state => by simp [squeezeWith]; rfl
  | more + 1, state => by
    simp only [squeezeWith, runFixed_bind, runFixed_queryPermutation, runFixed_pure]
    rw [runFixed_squeezeWith more]
    rfl

theorem runFixed_shake256With (data : List UInt8) (length : ℕ) :
    runFixed σ (shake256With queryPermutation data length) =
      shake256With (m := Id) (fun s ↦ σ s) data length := by
  simp only [shake256With, runFixed_bind, runFixed_pure, runFixed_absorbWith, runFixed_squeezeWith]
  rfl

end leanXmss.Spec
