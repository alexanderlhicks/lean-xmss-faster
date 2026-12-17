module

public import Fast.LeafBatch
public import Fast.VerifyHeader

@[expose] public section

namespace leanXMSS.Fast.VerifyCompression

open Spec FastKeccak FastKeccak.Leaf8

/-- Pack eight recovered endpoints into 18 lanes. The caller checks the
total length once, before reading nine consecutive groups. -/
def popGroup : List Node → Packed × List Node
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    (packEndpoints ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩, rest)
  | _ => (pack (Vector.replicate 25 0), [])

/-- The left branch contains the fixed schedule. The right branch
stores a completed digest for the general case. -/
abbrev Input := Sum (Blocks 9) Node

/-- Reuse the key generator's block layout without building a list of 167
boxed words. Preserve general compression for nonstandard inputs. -/
def prepare (P : Bytes) (index : Nat) (ends : List Node) : Input :=
  if P.length = N ∧ ends.length = 72 then
    let (a, r) := popGroup ends
    let (b, r) := popGroup r
    let (c, r) := popGroup r
    let (d, r) := popGroup r
    let (e, r) := popGroup r
    let (f, r) := popGroup r
    let (g, r) := popGroup r
    let (h, r) := popGroup r
    let (i, _) := popGroup r
    .inl (LeafBatch.compressionBlocksWith (verifyHeader P WOTS_PK index) a b c d e f g h i)
  else .inr (compress P index ends)

def absorb : (n : Nat) → Packed → Blocks n → Packed
  | 0, state, b => permute (xorRate state b)
  | n + 1, state, bs => absorb n (permute (xorRate state bs.1)) bs.2

def digest : Input → Node
  | .inl bs => digestNode (absorb 9 (pack (Vector.replicate 25 0)) bs)
  | .inr v => v

def digest8 (xs : Eight Input) : Eight Node :=
  match xs with
  | ⟨⟨.inl a, .inl b, .inl c, .inl d⟩, ⟨.inl e, .inl f, .inl g, .inl h⟩⟩ =>
    compress8 (n := 9) ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  | rest => rest.map digest

end leanXMSS.Fast.VerifyCompression
