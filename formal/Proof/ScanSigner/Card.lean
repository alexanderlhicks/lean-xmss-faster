module

public import Proof.Classification.ForgeryCases
public import Proof.Scheme.Code
public import Proof.Classification.Lanes
public import Proof.Base.QueryBound
public import Proof.FirstLane.Coupling
public import Proof.Game.EncodingTraced
public import Proof.Chains.TableList

section

@[expose] public section

/-!
# The number of codewords

`validDigests` is in bijection with the digit words of sum `T`, which `leanXmss.Generic.Code` counts.
-/

set_option maxRecDepth 100000

namespace leanXmss.Security.TargetSum

/-- A codeword is determined by its digits. -/
theorem validDigests_card_eq :
    validDigests.card = (Finset.univ.filter Valid : Finset Encoding).card := by
  apply Finset.card_bij (fun d _ => digestEncoding d)
  · intro d hd
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hd).2
    have h := decodeDigest_eq_some_iff.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 ▸ h.2⟩
  · intro d _ d' _ he
    exact digestEncoding_injective he
  · intro x hx
    obtain ⟨d, hd⟩ := digestEncoding_surjective x
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      x, decodeDigest_eq_some_iff.mpr ⟨hd, (Finset.mem_filter.mp hx).2⟩⟩, hd⟩

/-- The two libraries' digit words of sum `T` are the same set. -/
theorem card_valid_eq_codeCount :
    (Finset.univ.filter Valid : Finset Encoding).card =
      leanXmss.Generic.Codeword.codeCount leanXmss.Generic.targetSum := by
  have hv : ∀ x : Encoding, Valid x ↔ leanXmss.HashSig.digitSum x = leanXmss.Generic.targetSum := fun _ => by
    unfold Valid sum leanXmss.HashSig.digitSum
    exact Iff.rfl
  unfold leanXmss.Generic.Codeword.codeCount
  exact Finset.card_bij (fun x _ => x)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => h)
    (fun x hx =>
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hv x).mpr (Finset.mem_filter.mp hx).2⟩, rfl⟩)

theorem validDigests_card :
    validDigests.card = 171599407929672932648141304823101934536 := by
  rw [validDigests_card_eq, card_valid_eq_codeCount, leanXmss.Generic.Codeword.codeCount_target]

theorem two_pow_127_le_validDigests_card : 2 ^ 127 ≤ validDigests.card := by
  rw [validDigests_card]; norm_num

theorem validDigests_card_le_two_pow_128 : validDigests.card ≤ 2 ^ 128 := by
  rw [validDigests_card]; norm_num

end leanXmss.Security.TargetSum
end

end
