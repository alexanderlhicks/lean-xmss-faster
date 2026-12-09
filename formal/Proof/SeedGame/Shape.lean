module

public import Proof.SeedGame.SchemeSeed
public import Proof.Seed.ExpectedGuessing

section

@[expose] public section

/-!
# The inputs that name a seed

The key's seed `S_0` is named only by the 40-byte input `"leanXMSS" || S_0`, the scheme's seed `S`
only by a seed derivation's input, of at least 80 bytes (`SeedShape`). An input of the model's
tweakable hash has at least 48 bytes and a verification type byte, so it names no seed
(`not_seedShape_tweakable`). The two seeds drawn independently, an input names them with
probability at most `2^-256` (`shapedGuessBound_seeds`). Key generation's preparation queries only
inputs of at least 48 bytes (`preparation_long`), never `"leanXMSS" || S_0`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Security.Bridge

open Seeded

/-! ## Shapes -/

/-- An input naming a key's seed `S_0` or a scheme's seed `S`. -/
def SeedShape (input : HashInput) : Prop :=
  (∃ keySeed, KeySeedHit input keySeed) ∨ ∃ seed, DerivationSeedHit input seed

noncomputable instance : DecidablePred SeedShape := Classical.decPred _

theorem seedHashInput_length (keySeed : MasterSeed) :
    (leanXmss.Generic.seedHashInput keySeed).length = 40 := by
  simp [leanXmss.Generic.seedHashInput, leanXmss.Generic.seedTag, leanXmss.HashSig.littleEndianBytes]

theorem derivationSeedHit_length {input : HashInput} {seed : MasterSeed}
    (h : DerivationSeedHit input seed) : 80 ≤ input.length := by
  have hlen := congrArg List.length h.2
  simp only [List.length_take, List.length_drop, length_bytesLE] at hlen
  omega

theorem not_derivationSeedHit_of_keySeedHit {input : HashInput} {keySeed seed : MasterSeed}
    (h : KeySeedHit input keySeed) : ¬DerivationSeedHit input seed := fun hd => by
  have := derivationSeedHit_length hd
  rw [h, seedHashInput_length] at this
  omega

theorem typeByte_mod (step : BitVec 3) (tag : BitVec 5) :
    (UInt8.ofBitVec (step ++ tag)).toNat % 32 = tag.toNat := by
  simp only [UInt8.toNat_ofBitVec, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt tag.isLt, Nat.shiftLeft_eq]
  have := tag.isLt
  omega

/-- An input of the model's tweakable hash names no seed. -/
theorem not_seedShape_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : ¬SeedShape (tweakableHashInput parameter domain payload) := by
  rw [tweakableHashInput_eq]
  rintro (⟨keySeed, h⟩ | ⟨seed, h⟩)
  · have hlen := congrArg List.length h
    simp only [List.length_append, length_paddedBytes_parameter, length_fieldBytes, seedHashInput_length] at hlen
    omega
  · have htype := h.1
    unfold DerivationAddressType at htype
    rw [typeByte_eq] at htype
    have hmod := typeByte_mod (hashDomainFields domain).step (hashDomainFields domain).tag
    rcases htype with h0 | h0 | h0 <;> rw [h0, hashDomainFields_tag] at hmod <;> cases domain <;>
      simp [hashDomainTag] at hmod

theorem not_seedShape_of_tweakable {input : HashInput} (h : Tweakable input) : ¬SeedShape input := by
  obtain ⟨parameter, domain, payload, rfl⟩ := h
  exact not_seedShape_tweakableHashInput parameter domain payload

/-! ## The two seeds -/

/-- The scheme's seed `S` and the key's seed `S_0`, drawn independently. -/
noncomputable def sampleSeeds : ProbComp (MasterSeed × MasterSeed) := do
  let seed ← sampleMasterSeed
  let keySeed ← sampleMasterSeed
  pure (seed, keySeed)

/-- The input names `S_0` or `S`. -/
def SeedsHit (input : HashInput) (seeds : MasterSeed × MasterSeed) : Prop :=
  KeySeedHit input seeds.2 ∨ DerivationSeedHit input seeds.1

theorem prEvent_sampleSeeds_fst (p : MasterSeed → Prop) :
    Pr{let s ← sampleSeeds}[p s.1] = Pr{let s ← sampleMasterSeed}[p s] := by
  have h : Prod.fst <$> sampleSeeds = sampleMasterSeed >>= fun seed =>
      sampleMasterSeed >>= fun _ => (pure seed : ProbComp MasterSeed) := by
    simp [sampleSeeds]
  rw [← prEvent_map sampleSeeds Prod.fst p, h]
  exact (EvalDistEq.bind_right _ fun seed => OracleComp.EvalDistEq.bind_const _ _).trans
    (.of_eq (bind_pure _)) |>.prEvent_eq p

theorem prEvent_sampleSeeds_snd (p : MasterSeed → Prop) :
    Pr{let s ← sampleSeeds}[p s.2] = Pr{let s ← sampleMasterSeed}[p s] := by
  have h : Prod.snd <$> sampleSeeds = sampleMasterSeed >>= fun _ => sampleMasterSeed := by
    simp [sampleSeeds]
  rw [← prEvent_map sampleSeeds Prod.snd p, h]
  exact (OracleComp.EvalDistEq.bind_const _ _).prEvent_eq p

/-- An input names the two seeds with probability at most `2^-256`, and only a seed-shaped one. -/
theorem shapedGuessBound_seeds :
    ShapedGuessBound sampleSeeds SeedsHit SeedShape (1 / ((2 ^ 256 : Nat) : ℝ≥0∞)) where
  guess input := by
    by_cases hkey : ∃ keySeed, KeySeedHit input keySeed
    · obtain ⟨keySeed, hk⟩ := hkey
      calc _ = Pr{let s ← sampleSeeds}[KeySeedHit input s.2] :=
            prEvent_congr_of_support _ _ _ fun s _ =>
              or_iff_left (not_derivationSeedHit_of_keySeedHit hk)
        _ ≤ _ := (prEvent_sampleSeeds_snd _).trans_le (guessBound_keySeedHit input)
    · calc _ = Pr{let s ← sampleSeeds}[DerivationSeedHit input s.1] :=
            prEvent_congr_of_support _ _ _ fun s _ => or_iff_right fun h => hkey ⟨_, h⟩
        _ ≤ _ := (prEvent_sampleSeeds_fst _).trans_le (probEvent_derivationSeedHit_le input)
  shaped input seeds h := h.elim (fun hk => .inl ⟨_, hk⟩) fun hd => .inr ⟨_, hd⟩

/-! ## Query domains -/

theorem OnlyQueries.mono {α : Type} {S S' : HashInput → Prop} {c : OracleComp HashSpec α}
    (hc : OnlyQueries S c) (h : ∀ x, S x → S' x) : OnlyQueries S' c := by
  induction hc with
  | pure a => exact .pure a
  | query x hx next _ ih => exact .query x (h x hx) next ih

/-- A run changes the cache only at inputs the computation may query. -/
theorem OnlyQueries.run_cache_of_not {α : Type} {S : HashInput → Prop} {c : OracleComp HashSpec α}
    (hc : OnlyQueries S c) (cache : QueryCache HashSpec) (y : HashInput) (hy : ¬S y) :
    ∀ result ∈ support ((simulateQ randomOracle c).run cache), result.2 y = cache y := by
  induction hc generalizing cache with
  | pure a =>
      intro result hresult
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hresult
      subst hresult
      rfl
  | query x hx next _ ih =>
      intro result hresult
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hresult
      obtain ⟨⟨output, middle⟩, hmiddle, hresult⟩ := hresult
      rw [ih output middle result hresult,
        randomOracle_run_cache_eq x cache middle output hmiddle,
        QueryCache.cacheQuery_of_ne _ _ fun h => by subst h; exact hy hx]

theorem le_overlay_of_disjoint {E C : QueryCache HashSpec} (h : ∀ x, E x ≠ none → C x = none) :
    C ≤ overlay E C := by
  intro x a hx
  by_cases hE : E x = none
  · rwa [overlay_of_none hE]
  · rw [h x hE] at hx
    exact absurd hx (by simp)

/-- An input of at least 48 bytes, `pad(P) || A` and more. -/
def LongInput (input : HashInput) : Prop := 48 ≤ input.length

theorem tweakable_long {input : HashInput} (h : Tweakable input) : LongInput input := by
  obtain ⟨parameter, domain, payload, rfl⟩ := h
  simp only [LongInput, tweakableHashInput_eq, List.length_append, length_paddedBytes_parameter,
    length_fieldBytes]
  omega

theorem not_long_seedHashInput (keySeed : MasterSeed) :
    ¬LongInput (leanXmss.Generic.seedHashInput keySeed) := by
  simp [LongInput, seedHashInput_length]

theorem onlyQueries_queryTable {J : Type} [Fintype J] {S : HashInput → Prop} {inputs : J → HashInput}
    (h : ∀ j, S (inputs j)) :
    OnlyQueries S (queryTable (R := HashOutput) inputs) := by
  unfold queryTable
  exact (OnlyQueries.sequenceFin fun i => onlyQueries_query (h _)).map _

theorem paramInput_long (seed : MasterSeed) : LongInput (paramInput seed) := by
  simp [LongInput, paramInput_eq, length_fieldBytes, paramSuffix, length_bytesLE]

theorem otsInput_long (parameter : PublicParameter) (seed : MasterSeed) (pos : OtsPos) :
    LongInput (otsInput parameter seed pos) := by
  rw [LongInput, otsInput_eq]
  simp [length_fieldBytes, length_bytesLE]

theorem rndInput_long (parameter : PublicParameter) (seed : MasterSeed) (request : SignRequest) :
    LongInput (rndInput parameter seed request) := by
  rw [LongInput, rndInput_eq]
  simp only [List.length_append, length_paddedBytes_parameter, length_fieldBytes]
  omega

/-- Key generation's preparation queries only long inputs. -/
theorem preparation_long (seed : MasterSeed) : OnlyQueries LongInput (preparation seed) := by
  unfold preparation programDerivations
  exact ((onlyQueries_query (paramInput_long seed)).bind fun param =>
    (onlyQueries_queryTable fun pos => otsInput_long _ seed pos).bind fun ots =>
      (onlyQueries_queryTable fun request => rndInput_long _ seed request).bind fun rnd => .pure _).bind
    fun d => ((honestRun_tweakable d).mono fun _ => tweakable_long).withQueryLog.bind fun _ => .pure _

end leanXmss.Security.Bridge
end

end
