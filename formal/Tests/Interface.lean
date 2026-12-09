import Proof.Transfer.AdvBudget
import Proof.Transfer.VerifierMode
import Proof.Transfer.StatementGame
import Proof.Generic.OverPermutation
import Proof.Generic.RpmScheme
import Proof.Rpm.Cost
import Proof.Spec.Main
import Proof.Spec.Costs

/-!
# The interface, instantiated

The main theorems of the transfer (`Proof/Transfer/`) and of the encoding
(`Proof/Spec/Transport.lean`), applied first to any scheme, then to leanXMSS: from the random-oracle
model to the random-permutation model, from the proofs' game to the statement's counting modes, and
from the proofs' scheme to the scheme of `Scheme/Spec.lean`. The examples show the hypotheses a
scheme provides; they prove nothing new.
-/

open OracleComp OracleSpec leanXmss.Model leanXmss.Transfer leanXmss.Transfer.SufCma
open scoped ENNReal

namespace Tests

/-! ## Any scheme with a hash -/

section WithHash

variable {Seed PK SK Req Resp F : Type} (S : SchemeWithHash Seed PK SK Req Resp F)

/-- The RPM game on byte states against the ROM game: an adversary whose game makes at most `Q`
permutation calls loses at most `Q² / 2^509` against the simulator. -/
example (main : PK → OracleComp (KSpecB + (Req →ₒ Resp)) F) (q Q : ℕ)
    (hq : QueryCostAtMost (rpmGameB digestBytesEquivBitVec S main) oracleCallsB q)
    (hQ : QueryCostAtMost (rpmGameB digestBytesEquivBitVec S main) permCallsB Q) :
    Pr{let b ← rpmExperimentB digestBytesEquivBitVec S main}[b = true] ≤
      Pr{let r ← romExperiment S (romAdv digestBytesEquivBitVec main)}[r.1 = true] +
        (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  (rpm_le_romB digestBytesEquivBitVec S main q Q hq hQ).1

/-- A random-oracle bound at the adversary's own count, and bounds on the permutation calls of key
generation (`K`), of the signer on one request (`s`) and of the verifier (`V`): the advantage over
`π` at the adversary's own count, plus `Q² / 2^509` for the game's `Q = K + (q + s · N) + V`
calls. -/
example {bound : ℕ → ℝ≥0∞} {N K s V : ℕ} (hrom : RomBoundAdv S bound N)
    (hK : ∀ seed, QueryCostAtMost (S.overPermutation.generateKeys seed) permutationCallCost K)
    (hs : ∀ sk r, QueryCostAtMost (S.overPermutation.sign sk r) permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost (S.overPermutation.verify pk f) permutationCallCost V) :
    AdvantageAtMost S.overPermutation N fun q ↦
      bound q + ((K + (q + s * N) + V : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 :=
  advantageAtMost_of_romBoundAdv S hrom hK hs hV

end WithHash

/-! ## Any scheme of the statement -/

section Statement

variable {Seed PK SK Index M Sig : Type} [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]
  (scheme : SignatureScheme Seed PK SK Index M Sig)

/-- A bound on the proofs' game for at least as many signing requests as indices, at most
`(q + slack) · 2^-bits` below `2^bits` calls: security on every path. -/
example [Fintype Index] {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : AdvantageAtMost scheme.toSufCma N bound) (hN : Fintype.card Index ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits) :
    StronglyUnforgeableOnPaths scheme slack bits :=
  stronglyUnforgeableOnPaths_of_advantageAtMost scheme h hN hbound

/-- Security on every path with a slack of at most the calls of an accepting verification:
security in the mode that counts the adversary's own calls and the verification. -/
example {slack bits V : ℕ} (h : StronglyUnforgeableOnPaths scheme slack bits)
    (hV : AcceptCost scheme V) (hslack : slack ≤ V) :
    StronglyUnforgeable scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_directVerifier h hV hslack

/-- Security in a mode gives security in every larger mode, the one that counts everything
included. -/
example {bits : ℕ} (h : StronglyUnforgeable scheme {.direct, .verifier} bits) :
    StronglyUnforgeable scheme {.sign, .direct, .keygen, .signer, .verifier} bits :=
  h.mono_mode (by decide)

/-- Security carries over to a scheme that computes the same values in another encoding. -/
example {Seed' PK' SK' Index' M' Sig' : Type} [DecidableEq Index'] [DecidableEq M']
    [DecidableEq Sig'] {new : SignatureScheme Seed' PK' SK' Index' M' Sig'}
    (e : Encoding scheme new) {slack bits : ℕ} (h : StronglyUnforgeableOnPaths scheme slack bits) :
    StronglyUnforgeableOnPaths new slack bits :=
  e.stronglyUnforgeableOnPaths h

end Statement

/-! ## leanXMSS -/

section LeanXmss

open leanXmss.HashSig leanXmss.Generic leanXmss.Generic.RandomPermutationModel
  leanXmss.Generic.Cost leanXmss.Generic.Cost.KeyGenerationAndSigning
  leanXmss.Generic.Cost.Verification

/-- A random-oracle bound for the hash-query scheme with the crate's key, for `2^32` signing
requests: the advantage of the proofs' leanXMSS over `π`, with the permutation calls of key
generation, of the signer and of the verifier at their worst cases. -/
example {bound : ℕ → ℝ≥0∞} (hrom : RomBoundAdv schemeWithHashFromSeed bound lifetime) :
    AdvantageAtMost sufCmaScheme lifetime fun q ↦
      bound q + ((keygenCost + (q + signCost * lifetime) + verifyCost : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 :=
  advantageAtMost_of_overPermutation <| advantageAtMost_of_romBoundAdv _ hrom
    (fun seed ↦ scheme_eq ▸ sufCmaScheme_generateKeys_cost seed)
    (fun sk r ↦ scheme_eq ▸ sufCmaScheme_sign_cost sk r)
    (fun pk f ↦ scheme_eq ▸ sufCmaScheme_verify_cost pk f)

/-- A bound on the proofs' leanXMSS for at least `2^32` signing requests, at most
`(q + slack) · 2^-bits` below `2^bits` calls with `slack ≤ 120`: security of `Scheme/Spec.lean`'s
leanXMSS in the mode `{direct, verifier}`, through the statement's form of the proofs' scheme
(`xmssScheme`), the byte encoding (`Spec.encoding`) and the 120 calls of an accepting
verification. -/
example {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞} (h : AdvantageAtMost sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (hslack : slack ≤ 120) :
    StronglyUnforgeable leanXmss.Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_directVerifier
    (leanXmss.Spec.encoding.stronglyUnforgeableOnPaths
      (stronglyUnforgeableOnPaths_of_advantageAtMost leanXmss.Rpm.xmssScheme
        (leanXmss.Rpm.advantageAtMost_xmssScheme h) (by rw [Fintype.card_fin]; exact hN) hbound))
    (fun σ pk m s ↦ leanXmss.Spec.verify_accept_calls (permutationImpl σ) pk m s) hslack

/-- A hash of 112 bytes (the randomizer's or the message digest's input) makes one call of `π`,
and one of 2352 bytes (a leaf's input) 18. -/
example (a b : HashInput) (ha : a.length = 112) (hb : b.length = 2352) :
    QueryCostAtMost (OverPermutation.keccakHash queryPermutation a) permutationCallCost 1 ∧
      QueryCostAtMost (OverPermutation.keccakHash queryPermutation b) permutationCallCost 18 :=
  ⟨keccakHash_cost_le a (k := 0) (by omega), keccakHash_cost_le b (k := 17) (by omega)⟩

/-- A tweakable hash of a payload of at most 2304 bytes makes at most 18 calls of `π`. -/
example (P : PublicParameter) (fields : TweakFields) (payload : HashInput)
    (h : payload.length ≤ 2304) :
    QueryCostAtMost (th queryPermutation P fields payload) permutationCallCost 18 :=
  th_cost P fields payload h

end LeanXmss

end Tests
