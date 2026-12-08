import Scheme.Keccak

/-!
# Known answers of the Lean Keccak-256

`keccak256`, evaluated with `#guard` (compiled evaluation: nothing is added to the trusted base of
the theorems) against known answers: the empty message and `"abc"` (Ethereum's values), and the
byte ramps `0, 1, …, n - 1` around the 136-byte block boundary, from OpenSSL 3.5.5's
`openssl dgst -keccak-256`.
-/

namespace Tests

open leanXmss.Keccak leanXmss.Model

/-- The bytes `0, 1, …, n - 1`, modulo `256`. -/
def ramp (n : ℕ) : List UInt8 := (List.range n).map Nat.toUInt8

/-- The value of a hexadecimal digit. -/
def hexDigit (c : Char) : ℕ :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- The bytes of a lowercase hexadecimal string. -/
def hex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (16 * hexDigit a + hexDigit b).toUInt8 :: go rest
    | _ => []
  go s.toList

/-! ## Keccak-256 (the first set) -/

#guard keccak256 [] =
  #v[0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b]

/-- Keccak-256 of `"abc"`. -/
def abcDigest : Digest256 :=
  #v[0x4fa945ea7a65034e, 0x67d6c826a87bd4c7, 0x36a0643ae3e6d1c0, 0x456c2da18ff544ec]

#guard keccak256 [0x61, 0x62, 0x63] = abcDigest

/- The digest's bytes are Ethereum's `4e03657a…6c45`, and the empty message's `c5d24601…a470`. -/
#guard digestBytes abcDigest =
  hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"

#guard digestBytes (keccak256 []) =
  hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

#guard keccak256 (ramp 135) =
  #v[0x38adfae5ded9dfcb, 0xfd19a2956fb0d618, 0x2ea8f606170e0b29, 0x62cafae99c5b595a]

#guard keccak256 (ramp 136) =
  #v[0xe49c7fabf159e77c, 0x660a6bc270997137, 0xf87de1383efe11ff, 0x7e807f7d9cd2f59c]

#guard keccak256 (ramp 137) =
  #v[0x53848be6fad473ac, 0x95ce201a7c0064f7, 0x27320c1f86874199, 0xdbb1a3739ae9a8a3]

#guard keccak256 (ramp 272) =
  #v[0x0d9649e749ecf2fd, 0xd0f89a21a021853c, 0x16bd19bfb3e2303e, 0x6ed633f1eae00e15]

#guard keccak256 (ramp 300) =
  #v[0x0c30afa649e779a6, 0x8620d25522ffe736, 0xdccff982b327ab4e, 0xff36ba6335d1a45a]

-- Mutation: one byte changed.
#guard keccak256 [0x61, 0x62, 0x64] ≠ abcDigest

/-! ## Keccak-256 (OpenSSL's `openssl dgst -keccak-256`) -/

/-- Keccak-256 of the byte ramps: the lengths and OpenSSL's answers. -/
def keccakRamps : List (ℕ × List UInt8) := [
  (0, hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
  (84, hex "4a40f287c7b21ed8e07bda2c39a927cb3c489a4a3b2ecb38b5fad1b114c9b082"),
  (135, hex "cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62"),
  (136, hex "7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e"),
  (137, hex "ac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db"),
  (272, hex "fdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e"),
  (300, hex "a679e749a6af300c36e7ff2255d220864eab27b382f9cfdc5aa4d13563ba36ff")]

#guard keccakRamps.all fun v ↦ digestBytes (keccak256 (ramp v.1)) = v.2

end Tests
