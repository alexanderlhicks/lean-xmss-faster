module

public import Scheme.Keccak

@[expose] public section

/-!
# A digest as 32 bytes

The proofs' random oracle answers Keccak-256 as `32` bytes (`leanXmss.Transfer.DigestBytes`); the statement's
digest is four 64-bit words (`leanXmss.Keccak.Digest256`), whose bytes `Digest256.toBytes` lists, the
statement's `digestBytes` as a vector.
-/

namespace leanXmss.Transfer

open leanXmss.Model

/-- A 32-byte Keccak-256 digest. -/
abbrev DigestBytes := Vector UInt8 32

end leanXmss.Transfer

namespace leanXmss.Keccak

/-- The 32 bytes of a digest as a vector (`leanXmss.Transfer.DigestBytes`). -/
def Digest256.toBytes (digest : Digest256) : Vector UInt8 32 :=
  ⟨(Keccak.digestBytes digest).toArray, by
    obtain ⟨⟨l⟩, hl⟩ := digest
    match l, hl with
    | [_, _, _, _], _ => rfl⟩

end leanXmss.Keccak

end
