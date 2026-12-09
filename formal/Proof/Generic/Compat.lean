module

public import Proof.Generic.Definitions
public import Proof.Generic.WithHash

/-!
# The hash inputs by name

`Proof/Generic/Definitions.lean` states leanXMSS's tweakable hash (`thInput`, `th`,
`schemeSeedOf`, as `Scheme/Spec.lean` does). The proofs name the inputs of leanXMSS's calls:
`P || A || payload` at a hash domain's address, the seed derivations' and the randomizer's, the
scheme seed's; and the derivations themselves.
-/

@[expose] public section

namespace leanXmss.Generic

open leanXmss.HashSig

/-- The 16 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : HashInput :=
  addressBytes (hashDomainFields domain)

/-- The hash input `pad(P) || A || payload` of every tweakable hash call. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : HashInput :=
  padDigest parameter ++ tweakBytes domain ++ payload

/-- `"leanXMSS" || S_0`, the 40-byte input of the scheme's seed `S`. -/
def seedHashInput (keySeed : MasterSeed) : HashInput :=
  seedTag ++ littleEndianBytes 32 keySeed

/-- `pad(P) || A || S`. -/
def keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) : HashInput :=
  padDigest parameter ++ addressBytes (keygenDomainFields domain) ++ littleEndianBytes 32 seed

/-- `pad(P) || A_rnd(e) || S || M` (`RANDOMIZER = 7`): the randomizer base of a message. -/
def randomizerHashInput (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed)
    (message : Message) : HashInput :=
  thInput parameter (tweakFields 7 0 0 key)
    (littleEndianBytes 32 seed ++ littleEndianBytes 36 message)

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- `S = H("leanXMSS" || S_0)` (`schemeSeedOf`). -/
abbrev schemeSeed (keySeed : MasterSeed) : m MasterSeed :=
  Verification.taggedSeedWithHash seedTag keySeed

/-- One seed derivation, first 18 bytes. -/
abbrev deriveKey (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    m Digest :=
  Verification.thWithHash parameter (keygenDomainFields domain) (littleEndianBytes 32 seed)

/-- `R0`, the randomizer base of a message, first 18 bytes. -/
abbrev deriveRandomizer (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed)
    (message : Message) : m Randomizer :=
  Verification.thWithHash parameter (tweakFields 7 0 0 key)
    (littleEndianBytes 32 seed ++ littleEndianBytes 36 message)

theorem thInput_hashDomainFields (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    thInput parameter (hashDomainFields domain) payload =
      tweakableHashInput parameter domain payload := rfl

/-- The signer returned the forgery (`leanXmss.Transfer.SufCma.SignerReturnedForgery` at the requests'
messages). -/
abbrev SigningTranscript.Contains (log : OracleSpec.QueryLog SigningOracleSpec) (forgery : Forgery) : Prop :=
  leanXmss.Transfer.SufCma.SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature

end leanXmss.Generic
