module

public import Proof.Rom.Security

section

@[expose] public section

/-!
# leanXMSS in the random-permutation model

The ROM theorem at the adversary's own count (`Bridge.leanXmss_security`: at most `q` hash
calls of the adversary itself and `lifetime` signing requests, success at most
`Bridge.romAdversaryBound q`) is `leanXmss.Transfer.SufCma.RomBoundAdv` for the hash-query scheme
(`romBoundAdv`), passes to the crate's key, the seed `S_0` kept (`romBoundAdvFromSeed`), and moves
to the random-permutation model by `leanXmss.Transfer.SufCma.advantageAtMost_of_romBoundAdv`, which
adds the sponge's indifferentiability term `Q² / 2^509` for the game's worst-case permutation calls
`Q` (key generation, the signer and the verifier's from `leanXmss.Generic.Cost`).
-/
open OracleComp OracleSpec ENNReal leanXmss.Model leanXmss.Transfer leanXmss.Transfer.SufCma

namespace leanXmss.Security

/- A weight bound of a concrete game must not be unfolded: it recurses through the whole game. -/
attribute [local irreducible] leanXmss.Model.QueryCostAtMost

/-- The leanXMSS ROM experiment is the generic one. -/
theorem experiment_eq_romExperiment
    (main : leanXmss.HashSig.PublicKey →
      OracleComp (leanXmss.Generic.OracleWorld + leanXmss.Generic.SigningOracleSpec) leanXmss.Generic.Forgery) :
    leanXmss.Generic.Security.experiment ⟨main⟩ = romExperiment
        leanXmss.Generic.RandomPermutationModel.schemeWithHash main := by
  have h : leanXmss.Generic.Security.countedOracle = countedImpl := by
    unfold leanXmss.Generic.Security.countedOracle countedImpl
    congr 1
  unfold leanXmss.Generic.Security.experiment romExperiment
  rw [h]
  rfl

/-- A bound on a `0/1` weight is a bound on the number of queries it counts. -/
theorem isQueryBoundP_of_costAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (p : ι → Prop) [DecidablePred p] (w : ι → ℕ) (hw : ∀ t, w t = if p t then 1 else 0) :
    ∀ {oa : OracleComp spec α} {n : ℕ}, leanXmss.Model.QueryCostAtMost oa w n → IsQueryBoundP oa p n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure x => intro n _; trivial
  | query_bind t k ih =>
    intro n h
    rw [isWeightBound_query_bind_iff] at h
    rw [isQueryBoundP_query_bind_iff]
    have hk := fun u ↦ ih u (h.2 u)
    rw [hw t] at h hk
    by_cases hp : p t
    · simp only [hp, ite_true] at h hk ⊢
      exact ⟨Or.inr (by omega), hk⟩
    · simp only [hp, ite_false, Nat.sub_zero, not_false_eq_true, true_or, true_and] at h hk ⊢
      exact hk

/-- **The ROM theorem at the adversary's own count, in the form of
`leanXmss.Transfer.SufCma.RomBoundAdv`.** -/
theorem romBoundAdv : RomBoundAdv leanXmss.Generic.RandomPermutationModel.schemeWithHash
    Bridge.romAdversaryBound leanXmss.Generic.lifetime := by
  intro q main hq hr
  rw [← experiment_eq_romExperiment]
  exact Bridge.leanXmss_security q ⟨main⟩
    (fun pk ↦ isQueryBoundP_of_costAtMost _ advHashCalls (by rintro ((_ | _) | _) <;> rfl) (hq pk))
    (fun pk ↦ isQueryBoundP_of_costAtMost _ requestCalls (by rintro (_ | _) <;> rfl) (hr pk))

/-- leanXMSS's signer derives `S` again from the kept seed `S_0`: in the random-oracle model, after
key generation's derivation of `S` and `P`, a cache hit that returns them. -/
theorem keptKey_reruns : leanXmss.Generic.RandomPermutationModel.keptKey.Reruns := by
  intro seed c z hz c' hc'
  simp only [leanXmss.Generic.RandomPermutationModel.keptKey,
    leanXmss.Generic.KeyGenerationAndSigning.deriveSchemeSeedKey] at hz
  rw [liftM_bind, romRun_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have hle : w.2 ≤ z.2 := le_of_mem_support_run _ _ hz
  have hkey : z.1 = ⟨w.1, z.1.parameter⟩ := by
    have h := (mem_support_liftM_world _ _).mp (KeptKey.fst_mem_support_romRun' hz)
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h
    obtain ⟨parameter, -, h⟩ := h
    rw [h]
  simp only [leanXmss.Generic.RandomPermutationModel.keptKey,
    leanXmss.Generic.KeyGenerationAndSigning.rederiveSchemeSeedKey, liftM_bind, romRun_bind,
    run_rerun _ (noCoins_liftM _) c hw c' (le_trans hle hc'), pure_bind]
  rw [← hkey]
  rfl

/-- The ROM theorem at the adversary's own count for the crate's secret key, the seed `S_0` and the
public parameter, whose signer derives `S` again at each signature: those calls hit the random
oracle's cache (`leanXmss.Transfer.SufCma.KeptKey`). -/
theorem romBoundAdvFromSeed : RomBoundAdv leanXmss.Generic.RandomPermutationModel.schemeWithHashFromSeed
    Bridge.romAdversaryBound leanXmss.Generic.lifetime :=
  leanXmss.Generic.RandomPermutationModel.keptKey.romBoundAdv keptKey_reruns romBoundAdv

open leanXmss.Generic.Cost.KeyGenerationAndSigning leanXmss.Generic.Cost.Verification in
/-- **The bound in the random-permutation model** at the adversary's own `q` calls of `π` and `π⁻¹`
and at most `lifetime = 2^32` signing requests: the ROM bound at own count `q`
(`Bridge.romAdversaryBound`: `(2q + ownModelSlack) / 2^144` and two seed terms over `2^256`), plus the
sponge's `Q² / 2^509` for the game's worst-case permutation calls `Q`. -/
noncomputable def rpmBound (q : Nat) : ℝ≥0∞ :=
  Bridge.romAdversaryBound q +
    ((keygenCost + (q + signCost * leanXmss.Generic.lifetime) + verifyCost : Nat) : ℝ≥0∞) ^ 2 / 2 ^ 509

/-- **leanXMSS in the random-permutation model**: an adversary that itself makes at most `q` calls of
`π` and `π⁻¹` and at most `lifetime` signing requests forges with probability at most `rpmBound q`.
The scheme is the proofs' leanXMSS over `π` (`leanXmss.Generic.RandomPermutationModel.sufCmaScheme`),
the hash-query scheme over `π` (`leanXmss.Generic.RandomPermutationModel.scheme_eq`), whose key
generation, signer and verifier make at most `leanXmss.Generic.Cost.keygenCost`, `signCost` and
`verifyCost` permutation calls. -/
theorem leanXmss_rpm_security :
    AdvantageAtMost leanXmss.Generic.RandomPermutationModel.sufCmaScheme leanXmss.Generic.lifetime
      rpmBound := by
  apply leanXmss.Generic.RandomPermutationModel.advantageAtMost_of_overPermutation
  exact advantageAtMost_of_romBoundAdv
    leanXmss.Generic.RandomPermutationModel.schemeWithHashFromSeed romBoundAdvFromSeed
    (fun seed ↦ leanXmss.Generic.RandomPermutationModel.scheme_eq ▸
      leanXmss.Generic.Cost.sufCmaScheme_generateKeys_cost seed)
    (fun sk r ↦ leanXmss.Generic.RandomPermutationModel.scheme_eq ▸
      leanXmss.Generic.Cost.sufCmaScheme_sign_cost sk r)
    (fun pk f ↦ leanXmss.Generic.RandomPermutationModel.scheme_eq ▸
      leanXmss.Generic.Cost.sufCmaScheme_verify_cost pk f)

end leanXmss.Security
end

end
