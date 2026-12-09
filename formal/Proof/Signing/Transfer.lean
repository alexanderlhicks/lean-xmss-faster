module

public import Proof.Signing.Rom
public import Proof.Spec.Costs

@[expose] public section

/-!
# The signer's attempts over the random permutation

Key generation and one signature, with the flag of a failure or of more than `X` attempts as the
public key, make a scheme with the two hashes queries (`slowScheme`): its game against the adversary
that does nothing is won exactly when the signer of the specification fails or is slow
(`prEvent_tries_eq_game`). With the two random oracles the flag is raised with probability at most
`rho ^ X` whatever the adversary does (`romBoundAdv_slowScheme`), so over the random permutation
with at most `rho ^ X + Q² / 2^509`, `Q` the calls of key generation and one signature
(`tries_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Spec.Gen

open Model Transfer Transfer.SufCma Calls HashSig Generic

/-! ### Worst-case costs from runs -/

/-- A bound on the calls of every run is a worst-case bound. -/
theorem queryCostAtMost_of_runs {α : Type} {Q : ℕ} :
    ∀ (x : Perm α), Runs x (fun _ n ↦ n ≤ Q) → QueryCostAtMost x permutationCallCost Q := by
  intro x
  induction x using OracleComp.inductionOn generalizing Q with
  | pure a => intro _; trivial
  | query_bind t k ih =>
    intro h
    rw [isWeightBound_query_bind_iff]
    have hk : ∀ u, Runs (k u) fun _ n ↦ permutationCallCost t + n ≤ Q := by
      intro u r hr
      refine h (r.1, permutationCallCost t + r.2) ?_
      rw [withQueryCost_query_bind]
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
      exact ⟨u, by simp, r, hr, rfl⟩
    refine ⟨?_, fun u ↦ ih u fun r hr ↦ ?_⟩
    · obtain ⟨u⟩ : Nonempty (RandomPermutationOracles.Range t) := by
        rcases t with n | q
        · exact ⟨(0 : Fin (n + 1))⟩
        · exact ⟨Vector.replicate 25 0⟩
      obtain ⟨r, hr⟩ := support_nonempty (withQueryCost permutationCallCost (k u))
      have := hk u r hr
      omega
    · have := hk u r hr
      omega

/-- Key generation from a seed and one signature: at most `keygenCalls + signCalls` calls. -/
theorem runs_keygenSign (seed : Bytes) (hseed : seed.length = 32) (e : ℕ) (m : Bytes) :
    Runs (Spec.keygen seed >>= fun keys ↦ Spec.signTries keys.2 e m)
      fun _ n ↦ n ≤ keygenCalls + signCalls :=
  (runs_keygen seed hseed).bind fun keys n hk ↦ (runs_signTries keys.2 hk.1 e m).mono
    fun r n' h ↦ by
      rw [hk.2]
      have := h.2.1
      have := h.1
      unfold signCalls
      omega

/-! ### The scheme of the flag -/

open scoped Classical in
/-- The flag of a failed signature or of one of more than `X` attempts. -/
noncomputable def slowFlag (X : ℕ) (r : Option Bytes × ℕ) : Bool := decide (r.1 = none ∨ X < r.2)

theorem slowFlag_eq_true (X : ℕ) (r : Option Bytes × ℕ) :
    slowFlag X r = true ↔ (r.1 = none ∨ X < r.2) := by
  simp [slowFlag]

/-- Key generation and one signature of `m` at `e`, the flag as the public key. -/
noncomputable def slowScheme (X e : ℕ) (m : Bytes) :
    SchemeWithTwoHashes HashOutput XofOutput XofRead (Vector UInt8 32) Bool Unit Unit Unit Unit where
  sample := $ᵗ Vector UInt8 32
  keygen seed := (fun r ↦ (slowFlag X r, ())) <$>
    (keygen khH shH seed.toList >>= fun keys ↦ signTries khH shH keys.2 e m)
  sign _ _ := pure ()
  verify pk _ := pure pk
  win _ _ := true

/-- `slowScheme` over `π`. -/
noncomputable abbrev slowOver (X e : ℕ) (m : Bytes) :=
  (slowScheme X e m).overPermutation keccakReading xofReadingOf.len xofReadingOf.rd

theorem simulate_slow_keygen (X e : ℕ) (m : Bytes) (seed : Vector UInt8 32) :
    (slowOver X e m).generateKeys seed =
      (fun r ↦ (slowFlag X r, ())) <$>
        (Spec.keygen seed.toList >>= fun keys ↦ Spec.signTries keys.2 e m) := by
  change simulateQ overPi ((fun r ↦ (slowFlag X r, ())) <$>
    (keygen khH shH seed.toList >>= fun keys ↦ signTries khH shH keys.2 e m)) = _
  simp only [simulateQ_map, simulateQ_bind, simulate_keygen, simulate_signTries]

/-- The game against the adversary that does nothing is the flag of the signer of the
specification. -/
theorem forgeryGame_slowScheme (X e : ℕ) (m : Bytes) :
    SufCma.forgeryGame (slowOver X e m) (fun _ ↦ pure ()) =
      (fun r ↦ slowFlag X r) <$> (do
        let seed ← liftM ($ᵗ Vector UInt8 32 : ProbComp (Vector UInt8 32))
        let (_, sk) ← Spec.keygen seed.toList
        Spec.signTries sk e m) := by
  unfold SufCma.forgeryGame
  simp only [simulate_slow_keygen]
  simp [slowScheme, SchemeWithTwoHashes.overPermutation, map_bind]

theorem prEvent_tries_eq_game (X : ℕ) (index : Fin (2 ^ H)) (message : Vector UInt8 MSG_LEN) :
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM scheme.sampleSeed
        let (_, secretKey) ← scheme.generateKeys seed
        Spec.signTries secretKey index message.toList)}[out.1 = none ∨ X < out.2] =
      Pr{let b ← runWithRandomPermutation (SufCma.forgeryGame (slowOver X index message.toList)
        (fun _ ↦ pure ()))}[b = true] := by
  rw [forgeryGame_slowScheme, runWithRandomPermutation_map, prEvent_map]
  simp only [slowFlag_eq_true]
  rfl

/-! ### With the random oracles -/

theorem run_hashW {α : Type} (Y : OracleComp Hashes α) (c : Cache) :
    (simulateQ (RoSpec HashOutput XofOutput).romImpl (simulateQ (hashW xofPrefix) Y)).run c =
      roRun Y c := rfl

set_option exponentiation.threshold 20000 in
theorem prEvent_romGame_slowScheme_le (X : ℕ) {e : ℕ} (he : e < 2 ^ H) {m : Bytes}
    (hm : m.length = MSG_LEN) (hX : X ≤ ATTEMPTS)
    (main : Bool → OracleComp (World HashOutput XofOutput + (Unit →ₒ Unit)) Unit) :
    Pr{let b ← (simulateQ (RoSpec HashOutput XofOutput).romImpl
      (romGame xofPrefix (slowScheme X e m) main)).run' ∅}[b = true] ≤ rho ^ X := by
  unfold romGame
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, simulateQ_romImpl_liftM_run, bind_map_left,
    map_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun seed ↦ ?_
  rw [simulateQ_bind, StateT.run_bind, run_hashW, map_bind]
  refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _ (fun o ↦ o.1.1 = true) _ fun o ho ↦ ?_).trans ?_
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hb' ↦ ho ?_
    have hmem := support_simulateQ_run'_subset (RoSpec HashOutput XofOutput).romImpl _ o.2
      (by rw [StateT.run'_eq]; exact hb)
    rcases o with ⟨⟨pk, sk⟩, c⟩
    simp only [slowScheme, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Bool.true_and] at hmem
    obtain ⟨_, -, v, hv, rfl⟩ := hmem
    simp at hv
    subst hv
    exact hb'
  · simp only [slowScheme, roRun_map, prEvent_map, slowFlag_eq_true]
    exact keygenSign_rom _ he hm hX

/-- With the random oracles, whatever the adversary does, the flag is raised with probability at
most `rho ^ X`. -/
theorem romBoundAdv_slowScheme (X : ℕ) {e : ℕ} (he : e < 2 ^ H) {m : Bytes}
    (hm : m.length = MSG_LEN) (hX : X ≤ ATTEMPTS) :
    RomBoundAdv xofReadingOf.cut (slowScheme X e m) (fun _ ↦ rho ^ X) 0 := by
  intro q main _ _
  rw [prob_romExperiment]
  exact prEvent_romGame_slowScheme_le X he hm hX main

/-- **The signer's attempts over the random permutation**: after key generation from a uniform seed,
the signer fails or makes more than `X` attempts with probability at most `rho ^ X + Q² / 2^509`,
`Q` the calls of key generation and one signature. -/
theorem tries_le (X : ℕ) (hX : X ≤ ATTEMPTS) (index : Fin (2 ^ H))
    (message : Vector UInt8 MSG_LEN) :
    Pr{let out ← runWithRandomPermutation (do
        let seed ← liftM scheme.sampleSeed
        let (_, secretKey) ← scheme.generateKeys seed
        Spec.signTries secretKey index message.toList)}[out.1 = none ∨ X < out.2] ≤
      rho ^ X + (((keygenCalls + signCalls : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 509 := by
  rw [prEvent_tries_eq_game]
  have hK : ∀ seed, QueryCostAtMost ((slowOver X index message.toList).generateKeys
      seed) permutationCallCost (keygenCalls + signCalls) := by
    intro seed
    rw [simulate_slow_keygen]
    exact isWeightBound_map _ (queryCostAtMost_of_runs _ (runs_keygenSign _ (by simp) _ _))
  have h := advantageAtMost_of_romBoundAdv keccakReading xofReadingOf (slowScheme X index message.toList)
    (romBoundAdv_slowScheme X index.isLt (by simp) hX) hK
    (s := 0) (fun _ _ ↦ isWeightBound_pure _ _ _) (V := 0) (fun _ _ ↦ isWeightBound_pure _ _ _)
    0 (fun _ ↦ pure ()) (fun _ ↦ isWeightBound_pure _ _ _) (fun _ ↦ isWeightBound_pure _ _ _)
  simpa using h

end leanXmss.Spec.Gen
