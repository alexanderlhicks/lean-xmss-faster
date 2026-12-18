module

public import Fast.Hashes
public import HashSigTools.Fast.Eight

@[expose] public section

namespace leanXMSS.Fast

open Spec FastKeccak

/-- Sum the four base-four digits of a byte. -/
def weights : Array Nat := Array.ofFn fun i : Fin 256 ↦
  i.val / 64 % 4 + i.val / 16 % 4 + i.val / 4 % 4 + i.val % 4

@[inline] def byteWeight (b : UInt8) : UInt16 :=
  UInt16.ofNat <| weights[b.toNat]'(by simpa [weights] using b.toNat_lt)

@[inline] def wordWeight (w : UInt64) : UInt16 :=
  byteWeight w.toUInt8 + byteWeight (w >>> 8).toUInt8 +
  byteWeight (w >>> 16).toUInt8 + byteWeight (w >>> 24).toUInt8 +
  byteWeight (w >>> 32).toUInt8 + byteWeight (w >>> 40).toUInt8 +
  byteWeight (w >>> 48).toUInt8 + byteWeight (w >>> 56).toUInt8

/-- The sum of 80 base-four digits is at most 240. -/
def laneWeight (a b c : UInt64) : Nat :=
  (wordWeight a + wordWeight b + byteWeight c.toUInt8 + byteWeight (c >>> 8).toUInt8 +
    byteWeight (c >>> 16).toUInt8 + byteWeight (c >>> 24).toUInt8).toNat

/-- Only the first 20 bytes contribute to the 80-digit sum. -/
@[inline] def digestWeight (s : Packed) : Nat :=
  laneWeight s.a00 s.a01 s.a02

/-- The low two bytes of the big-endian randomizer are input bytes 18 and 19, bits 16–31 of
lane 2. -/
@[inline] def setLow (block : Packed) (low : Nat) : Packed :=
  { block with a02 := ((low / 256).toUInt8.toUInt64 <<< 16) |||
    (low.toUInt8.toUInt64 <<< 24) ||| block.a02 }

/-- Either a prepacked block or the two byte strings around the counter. -/
abbrev WeightTest := Sum Packed (Bytes × Bytes)

/-- Specialize the test to a run of at most 65536 counters. The ordinary input is
124 bytes. Keep the general sponge for unusually long arguments. -/
def weightTest (suffix : Bytes) (high : Nat) : WeightTest :=
  let headBytes := be 18 high
  if 20 + suffix.length < 128 then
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
      let R := be 18 high ++ be 2 low
      (some (R, Gen.digitsOf (keccak (R ++ suffix))), tried + 1)
    else if low = 65535 then
      let next := (high + 1) % 2 ^ 144
      searchLoop suffix remaining next 0 (weightTest suffix next) (tried + 1)
    else
      searchLoop suffix remaining high (low + 1) weight (tried + 1)

def WeightTest.eval8 (test : WeightTest) (low : Nat) : Eight Nat :=
  let counters : Eight Nat := ⟨⟨low, low + 1, low + 2, low + 3⟩,
    ⟨low + 4, low + 5, low + 6, low + 7⟩⟩
  match test with
  | .inl block => (Eight.permute8 (counters.map (setLow block))).map digestWeight
  | .inr _ => counters.map test.eval

def foundAt (suffix : Bytes) (high low tried : Nat) : Option (Bytes × List Nat) × Nat :=
  let R := be 18 high ++ be 2 low
  (some (R, Gen.digitsOf (keccak (R ++ suffix))), tried + 1)

/-- Consume eight trials only when the entire batch and the next counter share
the same high bytes. A carry takes at most eight scalar steps. -/
def search8 (suffix : Bytes) :
    Nat → Nat → Nat → WeightTest → Nat → Option (Bytes × List Nat) × Nat
  | n + 8, high, low, weight, tried =>
    if low < 65528 then
      let w := weight.eval8 low
      if w.lo.a = T then foundAt suffix high low tried
      else if w.lo.b = T then foundAt suffix high (low + 1) (tried + 1)
      else if w.lo.c = T then foundAt suffix high (low + 2) (tried + 2)
      else if w.lo.d = T then foundAt suffix high (low + 3) (tried + 3)
      else if w.hi.a = T then foundAt suffix high (low + 4) (tried + 4)
      else if w.hi.b = T then foundAt suffix high (low + 5) (tried + 5)
      else if w.hi.c = T then foundAt suffix high (low + 6) (tried + 6)
      else if w.hi.d = T then foundAt suffix high (low + 7) (tried + 7)
      else search8 suffix n high (low + 8) weight (tried + 8)
    else if weight.eval low = T then foundAt suffix high low tried
    else if low = 65535 then
      let next := (high + 1) % 2 ^ 144
      search8 suffix (n + 7) next 0 (weightTest suffix next) (tried + 1)
    else search8 suffix (n + 7) high (low + 1) weight (tried + 1)
  | n, high, low, weight, tried => searchLoop suffix n high low weight tried

/-- Count attempts on the tail-recursive search, including the first successful trial. -/
def randomizerTries (P root : Bytes) (e : Nat) (m : Bytes) (base limit start : Nat) :
    Option (Bytes × List Nat) × Nat :=
  let suffix := P ++ root ++ FRAME ++ m ++ be 4 e
  let x := (base + start) % 2 ^ (8 * N)
  let high := x / 65536
  search8 suffix limit high (x % 65536) (weightTest suffix high) 0

namespace ParallelSearch

abbrev Result := Option (Bytes × List Nat) × Nat
abbrev Search := Nat → Nat → Result

/-- Prepend a prefix of failed attempts. -/
def offset (tried : Nat) (r : Result) : Result := (r.1, tried + r.2)

/-- Combine adjacent counter ranges in search order. A hit on the left
discards the logical count as well as the result from the right. -/
@[noinline] def merge (left right : Result) : Result :=
  match left.1 with
  | some _ => left
  | none => offset left.2 right

def launch (search : Search) (width : Nat) : Nat → Nat → List (Task Result)
  | 0, _ => []
  | n+1, start =>
    let job := Task.spawn fun _ ↦ search width start
    job :: launch search width n (start + width)

/-- Strictly join the entire window, including speculative work after a hit.
The caller computes the final partial range while the workers run. -/
def collect (tail : Result) : List (Task Result) → Result
  | [] => tail
  | job :: jobs => merge job.get (collect tail jobs)

def window (search : Search) (width limit start : Nat) : Result :=
  let n := limit / width
  let jobs := launch search width n start
  let tail := search (limit % width) (start + n * width)
  collect tail jobs

/-- Limit speculation to one window and keep the loop tail recursive
even when the attempt budget is much larger than the expected search. -/
def loop (search : Search) (width span tail : Nat) : Nat → Nat → Nat → Result
  | 0, start, tried => offset tried (window search width tail start)
  | n+1, start, tried =>
    let r := window search width span start
    match r.1 with
    | some _ => offset tried r
    | none => loop search width span tail n (start + span) (tried + r.2)

end ParallelSearch

/-- Search up to 32 adjacent SIMD ranges at a time. Always compare
positions relative to the start, even across a 160-bit wraparound. -/
def randomizerTriesUsing (parallel : Bool) (P root : Bytes) (e : Nat) (m : Bytes)
    (base limit start : Nat) : ParallelSearch.Result :=
  let search := randomizerTries P root e m base
  let width := 2048
  let span := 32 * width
  if parallel ∧ width < limit then
    ParallelSearch.loop search width span (limit % span) (limit / span) start 0
  else search limit start

end leanXMSS.Fast
