module

public import Fast.Hashes
public import HashSigTools.Fast.Four

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- Sum the four base-four digits of a byte. -/
def weights : Array Nat := Array.ofFn fun i : Fin 256 ↦
  i.val / 64 % 4 + i.val / 16 % 4 + i.val / 4 % 4 + i.val % 4

@[inline] def byteWeight (b : UInt8) : Nat :=
  weights[b.toNat]'(by simpa [weights] using b.toNat_lt)

@[inline] def wordWeight (w : UInt64) : Nat :=
  byteWeight w.toUInt8 + byteWeight (w >>> 8).toUInt8 +
  byteWeight (w >>> 16).toUInt8 + byteWeight (w >>> 24).toUInt8 +
  byteWeight (w >>> 32).toUInt8 + byteWeight (w >>> 40).toUInt8 +
  byteWeight (w >>> 48).toUInt8 + byteWeight (w >>> 56).toUInt8

/-- Only the first 18 bytes contribute to the 72-digit sum. -/
def digestWeight (s : Packed) : Nat :=
  wordWeight s.a00 + wordWeight s.a01 + byteWeight s.a02.toUInt8 +
    byteWeight (s.a02 >>> 8).toUInt8

/-- The low two bytes of the big-endian randomizer occupy the bottom of lane 2. -/
def setLow (block : Packed) (low : Nat) : Packed :=
  { block with a02 := (low / 256).toUInt8.toUInt64 |||
    (low.toUInt8.toUInt64 <<< 8) ||| block.a02 }

/-- Either a prepacked block or the two byte strings around the counter. -/
abbrev WeightTest := Sum Packed (Bytes × Bytes)

/-- Specialize the test to a run of at most 65536 counters. The ordinary input is
122 bytes. Keep the general sponge for unusually long arguments. -/
def weightTest (suffix : Bytes) (high : Nat) : WeightTest :=
  let headBytes := be 16 high
  if 18 + suffix.length < 128 then
    .inl (sparseInit (headBytes ++ [0, 0] ++ suffix))
  else
    .inr (headBytes, suffix)

def WeightTest.eval (test : WeightTest) (low : Nat) : Nat :=
  match test with
  | .inl block => digestWeight (permute (setLow block low))
  | .inr (headBytes, suffix) => (Gen.digitsOf (keccak (headBytes ++ be 2 low ++ suffix))).sum

def searchLoop (suffix : Bytes) :
    Nat → Nat → Nat → WeightTest → Nat → Option (Bytes × List Nat) × Nat
  | 0, _, _, _, tried => (none, tried)
  | remaining + 1, high, low, weight, tried =>
    if weight.eval low = T then
      let R := be 16 high ++ be 2 low
      (some (R, Gen.digitsOf (keccak (R ++ suffix))), tried + 1)
    else if low = 65535 then
      let next := (high + 1) % 2 ^ 128
      searchLoop suffix remaining next 0 (weightTest suffix next) (tried + 1)
    else
      searchLoop suffix remaining high (low + 1) weight (tried + 1)

def WeightTest.eval4 (test : WeightTest) (low : Nat) : Four Nat :=
  let counters : Four Nat := ⟨low, low + 1, low + 2, low + 3⟩
  match test with
  | .inl block => (permute4 (counters.map (setLow block))).map digestWeight
  | .inr _ => counters.map test.eval

def foundAt (suffix : Bytes) (high low tried : Nat) : Option (Bytes × List Nat) × Nat :=
  let R := be 16 high ++ be 2 low
  (some (R, Gen.digitsOf (keccak (R ++ suffix))), tried + 1)

/-- Consume four trials only when the entire batch and the next counter share
the same high bytes. A carry takes at most four scalar steps. -/
def search4 (suffix : Bytes) :
    Nat → Nat → Nat → WeightTest → Nat → Option (Bytes × List Nat) × Nat
  | n + 4, high, low, weight, tried =>
    if low < 65532 then
      let w := weight.eval4 low
      if w.a = T then foundAt suffix high low tried
      else if w.b = T then foundAt suffix high (low + 1) (tried + 1)
      else if w.c = T then foundAt suffix high (low + 2) (tried + 2)
      else if w.d = T then foundAt suffix high (low + 3) (tried + 3)
      else search4 suffix n high (low + 4) weight (tried + 4)
    else if weight.eval low = T then foundAt suffix high low tried
    else if low = 65535 then
      let next := (high + 1) % 2 ^ 128
      search4 suffix (n + 3) next 0 (weightTest suffix next) (tried + 1)
    else search4 suffix (n + 3) high (low + 1) weight (tried + 1)
  | n, high, low, weight, tried => searchLoop suffix n high low weight tried

/-- Count attempts on the tail-recursive search, including the first successful trial. -/
def randomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    Option (Bytes × List Nat) × Nat :=
  let suffix := P ++ root ++ FRAME ++ m ++ be 4 e
  let x := (base + start) % 2 ^ (8 * N)
  let high := x / 65536
  search4 suffix limit high (x % 65536) (weightTest suffix high) 0

end leanXMSS.Fast
