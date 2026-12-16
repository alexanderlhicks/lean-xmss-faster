module

public import HashSigTools.Fast.Keccak

@[expose] public section

open HashSigTools

namespace FastKeccak

def littleEndianLaneArray (bytes : Array UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k =>
    acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64)) 0

theorem littleEndianLaneArray_eq (bytes : List UInt8) (i : Nat) :
    littleEndianLaneArray bytes.toArray i = Keccak.littleEndianLane bytes i := by
  simp [littleEndianLaneArray, Keccak.littleEndianLane, List.getD_eq_getElem?_getD]

section
variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def absorbBlockArray (state : KeccakState) (block : List UInt8) : m KeccakState :=
  let bytes := block.toArray
  π (Vector.ofFn fun i =>
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLaneArray bytes i else Keccak.lane state i)

omit [Monad m] in
theorem absorbBlockArray_eq (state : KeccakState) (block : List UInt8) :
    absorbBlockArray π state block = Keccak.absorbBlockWith π state block := by
  simp [absorbBlockArray, Keccak.absorbBlockWith, littleEndianLaneArray_eq]

def absorbArray (first : UInt8) : Nat → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockArray π state (Keccak.padBlock first data)
  | n + 1, state, data => do
    let state ← absorbBlockArray π state (data.take Keccak.rate)
    absorbArray first n state (data.drop Keccak.rate)

theorem absorbArray_eq (first : UInt8) (n : Nat) (state : KeccakState) (data : List UInt8) :
    absorbArray π first n state data = Keccak.absorbWith π first n state data := by
  induction n generalizing state data with
  | zero => simp [absorbArray, Keccak.absorbWith, absorbBlockArray_eq]
  | succ n ih => simp [absorbArray, Keccak.absorbWith, absorbBlockArray_eq, ih]

def keccak256Array (data : List UInt8) : m Keccak.Digest256 := do
  let state ← absorbArray π Keccak.padFirst (data.length / Keccak.rate) (Vector.replicate 25 0) data
  pure #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3]

theorem keccak256Array_eq (data : List UInt8) :
    keccak256Array π data = Keccak.keccak256With π data := by
  simp [keccak256Array, Keccak.keccak256With, absorbArray_eq]

end
end FastKeccak
