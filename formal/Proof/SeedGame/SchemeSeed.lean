module

public import Proof.SeedGame.Reduction

section

@[expose] public section

/-!
# The scheme's seed

Key generation first hashes the key's seed `S_0` into the scheme's seed `S = H("leanXMSS" || S_0)`.
The answer is uniform, so the real game is the game from a uniform `S`, over a cache whose one entry
names `S_0` (`keySeedCache`, `gameCore_eq_seedHash`, `run_seedHash`). An input names `S_0` with
probability at most `2^-256` (`guessBound_keySeedHit`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

/-- The input names the key's seed: it is the seed hash's input. -/
def KeySeedHit (input : HashInput) (keySeed : MasterSeed) : Prop :=
  input = leanXmss.Generic.seedHashInput keySeed

theorem guessBound_keySeedHit : GuessBound KeySeedHit := by
  intro input
  classical
  by_cases hexists : ∃ keySeed, KeySeedHit input keySeed
  · obtain ⟨keySeed, hkey⟩ := hexists
    have hevent : KeySeedHit input = fun other => other = keySeed := by
      funext other
      exact propext ⟨fun h => bytesLE_injective 32 (List.append_cancel_left (h.symm.trans hkey)),
        fun h => h ▸ hkey⟩
    rw [hevent]
    simp [sampleMasterSeed, MasterSeed, SampleableType.prEvent_uniformSample_eq_singleton]
  · have hempty : KeySeedHit input = fun _ => False := by
      funext keySeed
      exact propext ⟨fun h => hexists ⟨keySeed, h⟩, False.elim⟩
    simp [hempty]

/-- The cache after the seed hash of `S_0` answered `S`. -/
def keySeedCache (keySeed seed : MasterSeed) : QueryCache HashSpec :=
  (∅ : QueryCache HashSpec).cacheQuery (leanXmss.Generic.seedHashInput keySeed) seed

/-- The real game: sample `S_0`, hash it into `S`, then play the real game from `S`. -/
theorem gameCore_eq_seedHash (adversary : leanXmss.Generic.Security.Adversary) :
    (leanXmss.Generic.Security.gameCore adversary : OracleComp OracleWorld Bool) =
      (liftM sampleMasterSeed : OracleComp OracleWorld _) >>= fun keySeed =>
        liftM (OracleWorld.query (.inr (leanXmss.Generic.seedHashInput keySeed))) >>= realAfterSeed adversary := by
  rw [gameCore_eq]
  refine congrArg (fun k => (liftM sampleMasterSeed : OracleComp OracleWorld _) >>= k)
    (funext fun keySeed => ?_)
  rw [keygenFromSeed_eq, liftM_bind, bind_assoc]
  rfl

theorem run_seedHash (keySeed : MasterSeed) :
    (romImpl (.inr (leanXmss.Generic.seedHashInput keySeed))).run ∅ =
      (fun seed => (seed, keySeedCache keySeed seed)) <$> ($ᵗ HashOutput : ProbComp HashOutput) :=
  QueryImpl.withCaching_run_none _ (QueryCache.empty_apply _)

theorem evalDist_sampleMasterSeed : (sampleMasterSeed) =ᵈ ($ᵗ HashOutput : ProbComp HashOutput) := by
  unfold sampleMasterSeed
  exact EvalDistEq.of_forall_prEvent_eq fun p =>
    SampleableType.prEvent_uniformSample_inst_irrel (α := HashOutput) _ _ p

end leanXmss.Security.Bridge
end

end
