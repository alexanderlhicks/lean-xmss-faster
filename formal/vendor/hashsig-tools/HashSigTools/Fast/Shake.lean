module

public import HashSigTools.Fast.SingleBlock
public import HashSigTools.Reference.Shake

@[expose] public section

open HashSigTools

namespace FastKeccak

/-- Write a little-endian lane directly onto the remaining output. -/
def prependWord (w : UInt64) (rest : List UInt8) : List UInt8 :=
  w.toUInt8 :: (w >>> 8).toUInt8 :: (w >>> 16).toUInt8 :: (w >>> 24).toUInt8 ::
    (w >>> 32).toUInt8 :: (w >>> 40).toUInt8 :: (w >>> 48).toUInt8 :: (w >>> 56).toUInt8 :: rest

def prependRate (s : Packed) (rest : List UInt8) : List UInt8 :=
  prependWord s.a00 <| prependWord s.a01 <| prependWord s.a02 <| prependWord s.a03 <|
  prependWord s.a04 <| prependWord s.a05 <| prependWord s.a06 <| prependWord s.a07 <|
  prependWord s.a08 <| prependWord s.a09 <| prependWord s.a10 <| prependWord s.a11 <|
  prependWord s.a12 <| prependWord s.a13 <| prependWord s.a14 <| prependWord s.a15 <|
  prependWord s.a16 rest

def squeezePacked : Nat → Packed → List UInt8
  | 0, state => prependRate state []
  | more + 1, state => prependRate state (squeezePacked more (permute state))

def shake256 (data : List UInt8) (size : Nat) : Vector UInt8 size :=
  let state := absorbWithPad Keccak.shakePadFirst
    (data.length / Keccak.rate) (pack (Vector.replicate 25 0)) data
  Keccak.readPrefix size (squeezePacked ((size - 1) / Keccak.rate) state)

end FastKeccak
