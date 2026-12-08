module

public import Proof.Security.Deterministic.World

section

@[expose] public section

/-!
# A uniform table entry is a fresh randomizer

Lifted to the oracle world, the table signer's trials are the reference signer's bounded attempts
(`liftM_tableSignFrom`). The low `randomnessBits` bits of a uniform hash output are a uniform
randomizer base (`evalDist_randomizer`), so the table signer reading a uniform entry has the
reference signer's distribution (`evalDist_tableSign`).
-/

open OracleComp OracleSpec

namespace leanXmss.Security.Seeded

attribute [local irreducible] Concrete.precomputedSignAttempt

variable {State : Type}

/-- Lifted to the oracle world, the table signer's trials are the reference signer's. -/
theorem liftM_tableSignFrom (base : Randomness) (secretKey : leanXmss.Security.SecretKey)
    (leafIndex : LeafIndex) (message : Message) (attempts trial : Nat) :
    (liftM (tableSignFrom base secretKey leafIndex message attempts trial :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature)) =
      Concrete.precomputedSignBoundedAttempts secretKey leafIndex message base attempts trial := by
  induction attempts generalizing trial with
  | zero => simp [tableSignFrom, Concrete.precomputedSignBoundedAttempts]
  | succ attempts ih =>
      simp only [tableSignFrom, Concrete.precomputedSignBoundedAttempts, liftM_bind]
      apply bind_congr
      intro result
      cases result with
      | none => exact ih (trial + 1)
      | some signature => simp

/-- A hash output as its residual above an 18-byte randomizer and that randomizer. -/
def randomizerHalves : HashOutput ≃ (Residual × Randomness) where
  toFun output := (output.extractLsb' randomnessBits residualBits, output.extractLsb' 0 randomnessBits)
  invFun pair := pair.1 ++ pair.2
  left_inv output := BitVec.extractLsb'_append_extractLsb' (w := residualBits) (len := randomnessBits)
    (x := output)
  right_inv pair := by
    apply Prod.ext
    · exact BitVec.extractLsb'_append_eq_left
    · exact BitVec.extractLsb'_append_eq_right

noncomputable local instance : SampleableType Randomness := SampleableType.ofFintype Randomness

theorem evalDist_uniform_discard {A B : Type} [SampleableType A] (next : ProbComp B) :
    (do let _ ← $ᵗ A; next) =ᵈ (next) :=
  OracleComp.EvalDistEq.bind_const _ _

/-- The first 18 bytes of a uniform hash output are a uniform randomizer base. -/
theorem evalDist_randomizer :
    ((fun output : HashOutput => output.extractLsb' 0 randomnessBits) <$> ($ᵗ HashOutput)) =ᵈ
      (Concrete.signingRandomness) := by
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := HashOutput) (β := Residual × Randomness) randomizerHalves.bijective
  have hpair := evalDist_independent_uniform_pair (α := Residual) (β := Randomness)
  calc
    _ =ᵈ (Prod.snd <$> (randomizerHalves <$> ($ᵗ HashOutput))) := by
      simp only [Functor.map_map]; rfl
    _ =ᵈ (Prod.snd <$> ($ᵗ (Residual × Randomness))) := h.map _
    _ =ᵈ (Prod.snd <$> (do
        let high ← $ᵗ (Residual)
        let low ← $ᵗ Randomness
        pure (high, low))) := hpair.symm.map _
    _ =ᵈ _ := by
      simp only [map_bind, bind_pure_comp, Functor.map_map, id_map', Concrete.signingRandomness_eq]
      exact evalDist_uniform_discard (A := Residual) ($ᵗ Randomness)

/-- A uniform table entry as the randomizer base gives the reference signer. -/
theorem evalDist_tableSign (hash : QueryImpl HashSpec (StateT State ProbComp))
    (secretKey : leanXmss.Security.SecretKey) (leafIndex : LeafIndex) (message : Message) (state : State) :
    (do
      let output ← ($ᵗ HashOutput : ProbComp HashOutput)
      (simulateQ (worldHandler hash) (liftM (tableSign (fun _ => output) secretKey leafIndex message :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _)).run state) =ᵈ
      ((simulateQ (worldHandler hash) (Concrete.precomputedCappedSign secretKey leafIndex message)).run state) := by
  unfold tableSign Concrete.precomputedCappedSign
  simp only [liftM_tableSignFrom]
  rw [worldHandler_sampling_bind]
  refine EvalDistEq.trans (EvalDistEq.of_eq ?_) (evalDist_randomizer.bind_left _)
  rw [bind_map_left]

end leanXmss.Security.Seeded
end

end
