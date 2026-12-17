module

public import HashSigTools.Proof.Pack
public import HashSigTools.Proof.Round

@[expose] public section

open HashSigTools
namespace FastKeccak
theorem fold_round_eq (constants : List UInt64) (a : Packed) :
    unpack (constants.foldl round a) = constants.foldl Keccak.round (unpack a) := by
  induction constants generalizing a with
  | nil => rfl
  | cons rc rest ih => rw [List.foldl_cons, List.foldl_cons, ih, round_eq]


theorem permute_eq_fold (a : Packed) :
    permute a = Keccak.keccakRC.foldl round a := by
  simp only [permute, permuteWith, fourRounds, Keccak.keccakRC, List.foldl_cons, List.foldl_nil]

theorem permuteThree_eq (a : Packed) :
    permuteThree a = firstThree (permute a) := rfl

theorem keccakF1600_eq : @keccakF1600 = @Keccak.keccakF1600 := by
  funext a
  rw [keccakF1600, Keccak.keccakF1600, permute_eq_fold, fold_round_eq, unpack_pack]

end FastKeccak
