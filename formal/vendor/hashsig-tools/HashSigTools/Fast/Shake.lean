module

public import HashSigTools.Fast.Absorb
public import HashSigTools.Reference.Shake

@[expose] public section

open HashSigTools

namespace FastKeccak

/-- Extract each byte directly instead of constructing a list of eight bytes per read. -/
def rateBytes (state : KeccakState) : Vector UInt8 136 :=
  Vector.ofFn fun j : Fin 136 ↦
    (Keccak.lane state (j.val / 8) >>> (8 * (j.val % 8)).toUInt64).toUInt8

def squeeze : Nat → KeccakState → List (Vector UInt8 136)
  | 0, state => [rateBytes state]
  | more + 1, state => rateBytes state :: squeeze more (keccakF1600 state)

def shake256 (data : List UInt8) (size : Nat) : Vector UInt8 size :=
  let state := Id.run (absorbArray keccakF1600 Keccak.shakePadFirst
    (data.length / Keccak.rate) (Vector.replicate 25 0) data)
  let blocks := squeeze ((size - 1) / Keccak.rate) state
  Keccak.readPrefix size (blocks.flatMap Vector.toList)

end FastKeccak
