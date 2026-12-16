module

public import HashSigTools.Reference.Keccak

/-!
# SHAKE256, read to any length

SHAKE256 (FIPS 202) over any permutation of the Keccak state (`shake256With`; `shake256` over
Keccak-f[1600]): the sponge of Keccak-256 with the padding `0x1F ‖ 0^* ‖ 0x80` and an output of any
length. Reading `L ≥ 1` bytes of an `n`-byte message applies the permutation
`⌊n / 136⌋ + 1 + ⌊(L - 1) / 136⌋` times.
-/

@[expose] public section

namespace HashSigTools.Keccak

/-- SHAKE256's first padding byte (FIPS 202, Sections 6.2 and B.2). -/
def shakePadFirst : UInt8 := 0x1F

/-- The rate of a state, its first 136 bytes: byte `8i + k` is byte `k` of lane `i`. -/
def rateBytes (state : KeccakState) : Vector UInt8 136 :=
  Vector.ofFn fun j : Fin 136 ↦ (wordBytes (Keccak.lane state (j.val / 8))).getD (j.val % 8) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Squeezing: the rate of the state, then `more` times the permutation and the rate of the new
state. -/
def squeezeWith : (more : Nat) → KeccakState → m (List (Vector UInt8 136))
  | 0, state => pure [rateBytes state]
  | more + 1, state => do
    let next ← π state
    let rest ← squeezeWith more next
    pure (rateBytes state :: rest)

/-- Take the requested prefix, retaining the zero-default semantics for short input. -/
def readPrefix (n : Nat) (bytes : List UInt8) : Vector UInt8 n :=
  ⟨((bytes.take n).rightpad n 0).toArray, by
    simp only [List.size_toArray, List.rightpad, List.length_append, List.length_replicate]
    have h := List.length_take_le n bytes
    omega⟩

theorem readPrefix_eq (n : Nat) (bytes : List UInt8) :
    readPrefix n bytes = Vector.ofFn (fun j : Fin n => bytes.getD j.val 0) := by
  apply Vector.ext
  intro i hi
  simp only [readPrefix, Vector.getElem_mk, List.getElem_toArray, List.rightpad,
    Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases h : i < bytes.length
  · have ht : i < (bytes.take n).length := by rw [List.length_take]; omega
    rw [List.getElem_append_left ht, List.getElem_take, List.getElem?_eq_getElem h]
    rfl
  · have ht : (bytes.take n).length ≤ i := by
      rw [List.length_take]
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_of_not_gt h)
    rw [List.getElem_append_right ht, List.getElem_replicate, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

/-- SHAKE256 over a permutation `π`, read to `outputBytes` bytes: absorb the padded message, squeeze
`⌊(outputBytes - 1) / 136⌋ + 1` blocks and keep their first `outputBytes` bytes. -/
def shake256With (data : List UInt8) (outputBytes : Nat) : m (Vector UInt8 outputBytes) := do
  let state ← absorbWith π shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
  pure (readPrefix outputBytes (blocks.flatMap Vector.toList))

end With

/-- SHAKE256 read to `outputBytes` bytes, over Keccak-f[1600]. -/
def shake256 (data : List UInt8) (outputBytes : Nat) : Vector UInt8 outputBytes :=
  Id.run (shake256With (fun s ↦ pure (keccakF1600 s)) data outputBytes)

end HashSigTools.Keccak
