module

public import Scheme.Core.Reference

@[expose] public section

namespace leanXMSS.Spec.Ref

/-- Keccak-256 using the given permutation. -/
def keccak (f : KeccakState → KeccakState) (data : Bytes) : Bytes :=
  Keccak.digestBytes (Id.run (Keccak.keccak256With f data))

/-- SHAKE256 using the given permutation. -/
def shake (f : KeccakState → KeccakState) (data : Bytes) (length : Nat) : Bytes :=
  (Id.run (Keccak.shake256With f data length)).toList

def keygenWith (f : KeccakState → KeccakState) (count height cached : Nat) (S : Bytes) :
    Bytes × SecretKey :=
  Id.run (Gen.keygenWith (keccak f) (fun d r ↦ shake f d r.bytes) count height cached S)

def keygen (f : KeccakState → KeccakState) (S : Bytes) : Bytes × SecretKey :=
  keygenWith f (2 ^ H) H CACHED S

def sign (f : KeccakState → KeccakState) (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes :=
  Id.run (Gen.sign (keccak f) (fun d r ↦ shake f d r.bytes) sk e m)

def randomizerTries (f : KeccakState → KeccakState) (P root : Bytes) (e : Nat) (m : Bytes)
    (base limit start : Nat) : Option (Bytes × List Nat) × Nat :=
  Id.run (Gen.randomizerTries (keccak f) P root e m base limit start)

def signTriesWith (f : KeccakState → KeccakState) (limit cached height bound : Nat)
    (sk : SecretKey) (e : Nat) (m : Bytes) : Option Bytes × Nat :=
  Id.run (Gen.signTriesWith (keccak f) (fun d r ↦ shake f d r.bytes) limit cached height bound sk e m)

def verify (f : KeccakState → KeccakState) (pk : Bytes) (e : Nat) (m sig : Bytes) : Bool :=
  Id.run (Gen.verify (keccak f) pk e m sig)

end leanXMSS.Spec.Ref
