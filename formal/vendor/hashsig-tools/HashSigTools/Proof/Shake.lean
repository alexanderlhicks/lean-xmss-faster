module

public import HashSigTools.Fast.Shake
public import HashSigTools.Proof.SingleBlock

@[expose] public section

open HashSigTools

namespace FastKeccak

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem prependRate_eq (s : Packed) (rest : List UInt8) :
    prependRate s rest = (Keccak.rateBytes (unpack s)).toList ++ rest := by
  rw [Keccak.rateBytes, Vector.toList_ofFn]
  rfl

theorem squeezePacked_eq (n : Nat) (s : Packed) :
    squeezePacked n s =
      (Id.run (Keccak.squeezeWith keccakF1600 n (unpack s))).flatMap Vector.toList := by
  induction n generalizing s with
  | zero => simp [squeezePacked, prependRate_eq, Keccak.squeezeWith]
  | succ n ih =>
    have step : keccakF1600 (unpack s) = unpack (permute s) := by
      rw [keccakF1600, pack_unpack]
    simp only [squeezePacked, prependRate_eq, ih, Keccak.squeezeWith, Bind.bind, Pure.pure,
      Id.run, List.flatMap_cons, step]

theorem shake256_eq (data : List UInt8) (size : Nat) :
    shake256 data size = Id.run (Keccak.shake256With keccakF1600 data size) := by
  unfold shake256 Keccak.shake256With
  simp only [squeezePacked_eq, absorbWithPad_eq, unpack_pack, absorbArray_eq]
  rfl

end FastKeccak
