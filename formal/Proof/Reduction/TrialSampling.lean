module

public import Proof.Reduction.World
public import Proof.Spec.Bytes

section

@[expose] public section

/-!
# A uniform table entry is a fresh randomizer

Lifted to the oracle world, the table signer's trials are the reference signer's bounded attempts
(`liftM_tableSignFrom`). The randomizer base of a uniform hash output, its first 18 bytes read
big-endian, is uniform (`evalDist_randomizer`), so the table signer reading a uniform entry has the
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

/-- A randomizer's 18 bytes, read back big-endian. -/
def readBack (digest : Digest) : Randomness :=
  leanXmss.HashSig.ofBigEndianBytes 18 (bytesLE 18 digest)

theorem readBack_injective : Function.Injective readBack := by
  intro x y h
  have hn : (leanXmss.HashSig.ofBigEndianBytes 18 (bytesLE 18 x)).toNat =
      (leanXmss.HashSig.ofBigEndianBytes 18 (bytesLE 18 y)).toNat := congrArg BitVec.toNat h
  rw [leanXmss.Spec.ofBigEndianBytes_toNat, leanXmss.Spec.ofBigEndianBytes_toNat] at hn
  have hx := leanXmss.Spec.toNat_lt (bytesLE 18 x)
  have hy := leanXmss.Spec.toNat_lt (bytesLE 18 y)
  rw [length_bytesLE_digest] at hx hy
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hn
  have hb := congrArg (leanXmss.Spec.be 18) hn
  have ex := leanXmss.Spec.be_toNat (bytesLE 18 x)
  have ey := leanXmss.Spec.be_toNat (bytesLE 18 y)
  rw [length_bytesLE_digest] at ex ey
  rw [ex, ey] at hb
  exact bytesLE_injective 18 hb

theorem readBack_bijective : Function.Bijective readBack :=
  (Finite.injective_iff_bijective).mp readBack_injective

theorem take_bytesLE_keccakAnswer (output : HashOutput) :
    (bytesLE 32 (Bridge.keccakAnswer output)).take 18 = bytesLE 18 (truncateHash output) := by
  refine List.ext_getElem (by simp [bytesLE]) fun i h1 h2 => ?_
  have hi : i < 18 := by simpa [bytesLE] using h2
  simp only [bytesLE, List.getElem_take, List.getElem_ofFn]
  congr 1
  show (BitVec.extractLsb' (8 * i) 8 (output.extractLsb' 0 256)) = BitVec.extractLsb' (8 * i) 8 (output.extractLsb' 0 144)
  ext j hj
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  have : 8 * i + j < 144 := by omega
  have : 8 * i + j < 256 := by omega
  simp [*]

/-- The randomizer base of an answer is the read-back of its digest. -/
theorem randomizerBase_eq (output : HashOutput) :
    randomizerBase output = readBack (truncateHash output) := by
  unfold randomizerBase leanXmss.Generic.randomizerOf readBack
  rw [show leanXmss.HashSig.littleEndianBytes 32 (Bridge.keccakAnswer output) =
    bytesLE 32 (Bridge.keccakAnswer output) from rfl, take_bytesLE_keccakAnswer]

noncomputable local instance : SampleableType Randomness := SampleableType.ofFintype Randomness

theorem evalDist_uniform_discard {A B : Type} [SampleableType A] (next : ProbComp B) :
    (do let _ ← $ᵗ A; next) =ᵈ (next) :=
  OracleComp.EvalDistEq.bind_const _ _

/-- The randomizer base of a uniform hash output is a uniform randomizer. -/
theorem evalDist_randomizer :
    (randomizerBase <$> ($ᵗ HashOutput)) =ᵈ (Concrete.signingRandomness) := by
  have h1 : randomizerBase = readBack ∘ truncateHash := funext randomizerBase_eq
  rw [h1, Concrete.signingRandomness_eq]
  rw [show (readBack ∘ truncateHash) <$> ($ᵗ HashOutput : ProbComp HashOutput) =
    readBack <$> (truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput)) from
      (comp_map _ _ _)]
  exact (EvalDistEq.map Rom.evalDist_truncate_uniformHashOutput readBack).trans
    (SampleableType.map_uniformSample_evalDistEq_of_bijective readBack_bijective)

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
