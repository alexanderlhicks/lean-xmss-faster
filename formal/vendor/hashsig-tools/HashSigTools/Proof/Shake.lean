module

public import HashSigTools.Fast.Shake

@[expose] public section

open HashSigTools

namespace FastKeccak

theorem rateBytes_eq (state : KeccakState) : rateBytes state = Keccak.rateBytes state := by
  apply Vector.ext
  intro i hi
  have h : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp [rateBytes, Keccak.rateBytes, Keccak.wordBytes, List.getD_eq_getElem?_getD, h]

theorem squeeze_eq (n : Nat) (state : KeccakState) :
    squeeze n state = Id.run (Keccak.squeezeWith keccakF1600 n state) := by
  induction n generalizing state with
  | zero => simp [squeeze, rateBytes_eq, Keccak.squeezeWith]
  | succ n ih =>
    simp only [squeeze, rateBytes_eq, ih, Keccak.squeezeWith, Bind.bind, Pure.pure, Id.run]

theorem shake256_eq (data : List UInt8) (size : Nat) :
    shake256 data size = Id.run (Keccak.shake256With keccakF1600 data size) := by
  unfold shake256 Keccak.shake256With
  simp only [absorbArray_eq, squeeze_eq]
  rfl

end FastKeccak
