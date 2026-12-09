module

public import Model.Costs
public import Proof.Spec.CountSign
public import Proof.Spec.CountVerify

@[expose] public section

/-!
# The costs of the honest parties

The worst-case calls of `π` of the scheme of `Scheme/Spec.lean` (`costsAtMost`): key generation
`307 · 2^32 + 1`, a signature `2^32 + 314,587` (its search to its limit), a verification 120. An
accepting verification makes exactly 120 calls, whatever `π` answers (`verify_accept_calls_eq`), so
at least 120 under any answers of the oracles (`verify_accept_calls`). A signature makes
`signFixed = 314,587` calls plus one per attempt of its search (`slow_of_tries`), so a bound on the
attempts of `signTries` over the random permutation bounds the calls of the signer
(`signsWithin_of_tries`).

Every bound holds on every run, whatever `π` answers: on the support of the computation counted by
`withQueryCost`, which contains the support of any of its simulations.
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Spec

open Model Calls

namespace Calls

/-- An event that no output of `oa` has, whatever `π` answers, has probability zero in the model. -/
theorem prEvent_run_eq_zero {α : Type} (oa : Perm α) (p : α → Prop)
    (h : ∀ a ∈ support oa, ¬ p a) : Pr{let a ← runWithRandomPermutation oa}[p a] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦
    h a (support_simulateQ_run'_subset lazyRandomPermutationOracles oa [] ha)

theorem runWithRandomPermutation_map {α β : Type} (f : α → β) (oa : Perm α) :
    runWithRandomPermutation (f <$> oa) = f <$> runWithRandomPermutation oa := by
  simp [runWithRandomPermutation, simulateQ_map]

/-- Key generation returns a well-formed secret key, whatever `π` answers. -/
theorem wellFormed_of_mem_support {seed : Vector UInt8 32} {keys : Bytes × SecretKey}
    (h : keys ∈ support (scheme.generateKeys seed)) : keys.2.WellFormed := by
  obtain ⟨n, hn⟩ := exists_mem_support_withQueryCost permutationCallCost h
  exact (runs_keygen seed.toList (by simp) _ hn).1

/-- The signer under a well-formed secret key: at most `signCalls` calls. -/
theorem runs_sign (sk : SecretKey) (hsk : sk.WellFormed) (e : ℕ) (m : Bytes) :
    Runs (sign sk e m) fun _ n ↦ n ≤ signCalls := by
  rw [← signTries_fst]
  exact Runs.map ((runs_signTries sk hsk e m).mono fun _ _ h ↦
    h.2.1.trans (Nat.add_le_add_left h.1 _))

end Calls

/-- The honest parties' worst case: key generation makes at most `307 · 2^32 + 1` calls of `π`, a
signature at most `2^32 + 314,587` and a verification at most 120. -/
theorem costsAtMost : CostsAtMost scheme 1_318_554_959_873 4_295_281_883 120 := by
  refine ⟨fun seed ↦ ?_, fun seed e m ↦ ?_, fun pk m sig ↦ ?_⟩
  · refine prEvent_run_eq_zero _ _ fun out hout ↦ ?_
    rw [(runs_keygen seed.toList (by simp) out hout).2, keygenCalls_eq]
    exact lt_irrefl _
  · refine prEvent_run_eq_zero _ _ fun out hout ↦ ?_
    rw [mem_support_bind_iff] at hout
    obtain ⟨⟨pk, sk⟩, hkeys, hout⟩ := hout
    have := runs_sign sk (wellFormed_of_mem_support hkeys) e m.toList out hout
    rw [signCalls_eq] at this
    exact Nat.not_lt.mpr this
  · refine prEvent_run_eq_zero _ _ fun out hout ↦ ?_
    have := (runs_verify pk m.toList sig out hout).1
    rw [verifyCalls_eq] at this
    exact Nat.not_lt.mpr this

/-! ### Accepting verifications -/

/-- An accepting verification makes exactly 120 calls of `π`, whatever `π` answers: the digest, the
69 steps to the chain ends from digits of sum `T`, the 18 calls of the leaf and the 32 nodes. -/
theorem verify_accept_calls_eq (pk : Bytes) (message : Vector UInt8 MSG_LEN) (signature : Bytes) :
    ∀ out ∈ support (withQueryCost permutationCallCost (scheme.verify pk message signature)),
      out.1 = true → out.2 = 120 :=
  fun out hout hacc ↦ ((runs_verify _ _ _ out hout).2 hacc).trans verifyCalls_eq

/-- Under any answers of the oracles (a fixed permutation, say), an accepting verification makes at
least 120 calls of `π`. -/
theorem verify_accept_calls (impl : QueryImpl RandomPermutationOracles ProbComp) (pk : Bytes)
    (message : Vector UInt8 MSG_LEN) (signature : Bytes) :
    ∀ out ∈ support (simulateQ impl
        (withQueryCost permutationCallCost (scheme.verify pk message signature))),
      out.1 = true → 120 ≤ out.2 :=
  fun out hout hacc ↦
    (verify_accept_calls_eq pk message signature out (support_simulateQ_subset impl _ hout) hacc).ge

/-! ### Signing within a number of calls -/

/-- Under a well-formed secret key, whatever `π` answers, a failed signature or one of more than
`signFixed + X` calls is a failed signature or one whose search made more than `X` attempts. -/
theorem slow_of_tries {sk : SecretKey} (hsk : sk.WellFormed) (e : ℕ) (m : Bytes) (X : ℕ) :
    ∀ out ∈ support (withQueryCost permutationCallCost (signTries sk e m)),
      (out.1.1 = none ∨ signFixed + X < out.2) → out.1.1 = none ∨ X < out.1.2 := by
  intro out hout h
  have hcalls := (runs_signTries sk hsk e m out hout).2.1
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- A bound on the attempts of the signer's search, with its failure probability, over the seed and
the random permutation, is a bound on the calls of the signer: `signFixed` more. -/
theorem signsWithin_of_tries (X : ℕ) (ε : ℝ≥0∞)
    (h : ∀ (index : Fin (2 ^ H)) (message : Vector UInt8 MSG_LEN),
      Pr{let out ← runWithRandomPermutation (do
          let seed ← liftM scheme.sampleSeed
          let (_, secretKey) ← scheme.generateKeys seed
          signTries secretKey index message.toList)}[out.1 = none ∨ X < out.2] ≤ ε) :
    SignsWithin scheme (signFixed + X) ε := by
  intro index message
  refine le_trans ?_ (h index message)
  let G : Perm ((Option Bytes × ℕ) × ℕ) := do
    let seed ← liftM scheme.sampleSeed
    let (_, secretKey) ← scheme.generateKeys seed
    withQueryCost permutationCallCost (signTries secretKey index message.toList)
  have hS : (do
      let seed ← liftM scheme.sampleSeed
      let (_, secretKey) ← scheme.generateKeys seed
      withQueryCost permutationCallCost (scheme.sign secretKey index message)) =
      (fun r ↦ (r.1.1, r.2)) <$> G := by
    simp only [G, map_bind]
    refine bind_congr fun _ ↦ bind_congr fun keys ↦ ?_
    rcases keys with ⟨pk, sk⟩
    rw [← withQueryCost_map, signTries_fst]
    rfl
  have hT : (do
      let seed ← liftM scheme.sampleSeed
      let (_, secretKey) ← scheme.generateKeys seed
      signTries secretKey index message.toList) = Prod.fst <$> G := by
    simp only [G, map_bind]
    refine bind_congr fun _ ↦ bind_congr fun keys ↦ ?_
    rcases keys with ⟨pk, sk⟩
    rw [fst_map_withQueryCost]
  rw [hS, hT, runWithRandomPermutation_map, runWithRandomPermutation_map, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun r hr hev ↦ ?_
  have hr' := support_simulateQ_run'_subset _ G [] hr
  simp only [G, mem_support_bind_iff] at hr'
  obtain ⟨_, -, ⟨pk, sk⟩, hkeys, hr'⟩ := hr'
  exact slow_of_tries (wellFormed_of_mem_support hkeys) _ _ X r hr' hev

end leanXmss.Spec
