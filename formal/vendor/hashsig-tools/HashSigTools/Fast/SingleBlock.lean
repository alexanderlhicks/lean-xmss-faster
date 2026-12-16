module

public import HashSigTools.Fast.Absorb

@[expose] public section

open HashSigTools
namespace FastKeccak

def byte (bytes : Array UInt8) (i : Nat) : UInt64 :=
  (bytes.getD i 0).toUInt64

def readWord (bytes : Array UInt8) (offset : Nat) : UInt64 :=
  (byte bytes (offset + 0) <<< 0) |||
  (byte bytes (offset + 1) <<< 8) |||
  (byte bytes (offset + 2) <<< 16) |||
  (byte bytes (offset + 3) <<< 24) |||
  (byte bytes (offset + 4) <<< 32) |||
  (byte bytes (offset + 5) <<< 40) |||
  (byte bytes (offset + 6) <<< 48) |||
  (byte bytes (offset + 7) <<< 56)

def padSingle (data : List UInt8) : Array UInt8 :=
  let block := data.toArray ++ Array.replicate (136 - data.length) 0
  let block := block.modify data.length (· ^^^ Keccak.padFirst)
  block.modify 135 (· ^^^ Keccak.padLast)

@[inline] def loadBlock (word : Nat → UInt64) : Packed :=
  ⟨
    word 0, word 8, word 16, word 24, word 32, word 40, word 48, word 56, word 64,
    word 72, word 80, word 88, word 96, word 104, word 112, word 120, word 128, 0, 0, 0,
    0, 0, 0, 0, 0
  ⟩

def singleInit (bytes : Array UInt8) : Packed := loadBlock (readWord bytes)

/-- Inputs shorter than 128 bytes leave the final rate lane free for the last padding byte. -/
def sparseInit (data : List UInt8) : Packed :=
  let bytes := data.toArray.push Keccak.padFirst
  loadBlock fun offset ↦
    if offset = 128 then 0x8000000000000000
    else if offset < bytes.size then readWord bytes offset else 0

def vectorDigest (s : KeccakState) : Keccak.Digest256 :=
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

def packedDigest (s : Packed) : Keccak.Digest256 :=
  #v[s.a00, s.a01, s.a02, s.a03]

def singleDigest (data : List UInt8) : Keccak.Digest256 :=
  packedDigest (permute (singleInit (padSingle data)))

def xorRate (state block : Packed) : Packed :=
  { state with
    a00 := state.a00 ^^^ block.a00
    a01 := state.a01 ^^^ block.a01
    a02 := state.a02 ^^^ block.a02
    a03 := state.a03 ^^^ block.a03
    a04 := state.a04 ^^^ block.a04
    a05 := state.a05 ^^^ block.a05
    a06 := state.a06 ^^^ block.a06
    a07 := state.a07 ^^^ block.a07
    a08 := state.a08 ^^^ block.a08
    a09 := state.a09 ^^^ block.a09
    a10 := state.a10 ^^^ block.a10
    a11 := state.a11 ^^^ block.a11
    a12 := state.a12 ^^^ block.a12
    a13 := state.a13 ^^^ block.a13
    a14 := state.a14 ^^^ block.a14
    a15 := state.a15 ^^^ block.a15
    a16 := state.a16 ^^^ block.a16 }

def absorbPackedBlock (state : Packed) (block : List UInt8) : Packed :=
  permute (xorRate state (singleInit block.toArray))

def absorbPacked : Nat → Packed → List UInt8 → Packed
  | 0, state, data => absorbPackedBlock state (Keccak.padBlock Keccak.padFirst data)
  | n + 1, state, data =>
    absorbPacked n (absorbPackedBlock state (data.take Keccak.rate)) (data.drop Keccak.rate)

def keccak256Packed (data : List UInt8) : Keccak.Digest256 :=
  packedDigest (absorbPacked (data.length / Keccak.rate)
    (pack (Vector.replicate 25 0)) data)

def keccak256Short (data : List UInt8) : Keccak.Digest256 :=
  let size := data.length
  if size < 128 then packedDigest (permute (sparseInit data))
  else if size < Keccak.rate then singleDigest data
  else keccak256Packed data


end FastKeccak
