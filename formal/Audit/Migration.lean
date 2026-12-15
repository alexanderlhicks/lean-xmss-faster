module

public import Audit.Pin8bb05c9.Spec
public import Scheme.Spec
public import Proof.Spec.Lists
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The specification is the audited one

`Audit/Pin8bb05c9/` holds the scheme's three files as audit pin `8bb05c9` reviewed them. The theorems
below show that the specification of this tree computes exactly what the audited one computes, query by
query: key generation, the path, signing and verification. The audited secret key is a structure of
its own with the same fields (`StatementsCheck.lean` prints both), carried over by `SecretKey.current`.
-/

open OracleComp

namespace leanXMSS.Audit8bb05c9

/-! ### The sponges -/

namespace Keccak

variable {m : Type → Type} [Monad m] (π : Model.KeccakState → m Model.KeccakState)

theorem absorbWith_eq (first : UInt8) (blocks : ℕ) (state : Model.KeccakState) (data : List UInt8) :
    absorbWith π first blocks state data = leanXMSS.Keccak.absorbWith π first blocks state data := by
  induction blocks generalizing state data with
  | zero => rfl
  | succ blocks ih =>
    simp only [absorbWith, leanXMSS.Keccak.absorbWith, ih]
    rfl

theorem squeezeWith_eq (more : ℕ) (state : Model.KeccakState) :
    squeezeWith π more state = leanXMSS.Keccak.squeezeWith π more state := by
  induction more generalizing state with
  | zero => rfl
  | succ more ih =>
    simp only [squeezeWith, leanXMSS.Keccak.squeezeWith, ih]
    rfl

theorem keccak256With_eq : keccak256With π = leanXMSS.Keccak.keccak256With π := by
  funext data
  simp only [keccak256With, leanXMSS.Keccak.keccak256With, absorbWith_eq]
  rfl

theorem shake256With_eq : shake256With π = leanXMSS.Keccak.shake256With π := by
  funext data length
  simp only [shake256With, leanXMSS.Keccak.shake256With, leanXMSS.Keccak.readPrefix_eq,
    absorbWith_eq, squeezeWith_eq]
  rfl

end Keccak

namespace Spec

theorem keccak256_eq : keccak256 = leanXMSS.Spec.keccak256 := by
  funext data
  simp only [keccak256, leanXMSS.Spec.keccak256, Keccak.keccak256With_eq]
  rfl

theorem shake256_eq : shake256 = leanXMSS.Spec.shake256 := by
  funext data length
  simp only [shake256, leanXMSS.Spec.shake256, Keccak.shake256With_eq]

/-! ### Keys -/

/-- The audited secret key, as this tree's secret key: the same fields, in the same order. -/
def SecretKey.current (sk : SecretKey) : leanXMSS.Spec.SecretKey :=
  ⟨sk.S, sk.P, sk.prf, sk.root, sk.upper⟩

/-! ### The algorithms -/

theorem chunks_eq (xs : Bytes) (n : ℕ) : chunks xs n = leanXMSS.Spec.chunks xs n :=
  (leanXMSS.Spec.chunks_eq_toChunks xs n).symm

theorem merkle_eq (node : ℕ → ℕ → Bytes → Perm Bytes) (first height : ℕ) (leaves : List Bytes) :
    merkle node first height leaves = leanXMSS.Spec.merkle node first height leaves := by
  induction height with
  | zero => rfl
  | succ height ih =>
    rw [merkle, leanXMSS.Spec.merkle, leanXMSS.Spec.Gen.merkle, ← leanXMSS.Spec.merkle, ih]

theorem th_eq : th = leanXMSS.Spec.th := by
  funext P address x
  simp only [th, leanXMSS.Spec.th, leanXMSS.Spec.Gen.th, keccak256_eq]
  rfl

theorem chain_eq : chain = leanXMSS.Spec.chain := by
  funext P e i value start stop
  simp only [chain, leanXMSS.Spec.chain, leanXMSS.Spec.Gen.chain, th_eq]
  rfl

theorem digits_eq : digits = leanXMSS.Spec.digits := by
  funext P root e m R
  simp only [digits, leanXMSS.Spec.digits, leanXMSS.Spec.Gen.digits, keccak256_eq]
  rfl

theorem secrets_eq : secrets = leanXMSS.Spec.secrets := by
  funext P S count address
  simp only [secrets, leanXMSS.Spec.secrets, shake256_eq, chunks_eq]
  rfl

theorem wotsSecrets_eq : wotsSecrets = leanXMSS.Spec.wotsSecrets := by
  funext P S e
  simp only [wotsSecrets, secrets, leanXMSS.Spec.wotsSecrets, leanXMSS.Spec.Gen.wotsSecrets,
    leanXMSS.Spec.oracleShake, shake256_eq, chunks_eq]
  rfl

theorem treeNode_eq : treeNode = leanXMSS.Spec.treeNode := by
  funext P z j x
  simp only [treeNode, leanXMSS.Spec.treeNode, leanXMSS.Spec.Gen.treeNode, th_eq]
  rfl

theorem wotsPk_eq : wotsPk = leanXMSS.Spec.wotsPk := by
  funext P S e
  simp only [wotsPk, leanXMSS.Spec.wotsPk, leanXMSS.Spec.Gen.wotsPk, wotsSecrets_eq, chain_eq, th_eq]
  rfl

theorem wotsPkFromSig_eq : wotsPkFromSig = leanXMSS.Spec.wotsPkFromSig := by
  funext P root e m R values
  simp only [wotsPkFromSig, leanXMSS.Spec.wotsPkFromSig, leanXMSS.Spec.Gen.wotsPkFromSig, digits_eq,
    chunks_eq, chain_eq, th_eq]
  rfl

theorem climb_eq : climb = leanXMSS.Spec.climb := rfl

/-! ### Key generation, signing, verification -/

theorem keygen_eq (S : Bytes) :
    (fun r ↦ (r.1, r.2.current)) <$> keygen S = leanXMSS.Spec.keygen S := by
  simp only [keygen, leanXMSS.Spec.keygen, leanXMSS.Spec.Gen.keygen, leanXMSS.Spec.Gen.keygenWith,
    leanXMSS.Spec.oracleShake, shake256_eq, wotsPk_eq, merkle_eq, treeNode_eq, map_bind, map_pure,
    SecretKey.current]
  rfl

theorem randomizer_eq (P root : Bytes) (e : ℕ) (m : Bytes) (R0 attempts c : ℕ) :
    randomizer P root e m R0 attempts c = leanXMSS.Spec.randomizer P root e m R0 attempts c := by
  induction attempts generalizing c with
  | zero => rfl
  | succ attempts ih =>
    rw [randomizer, leanXMSS.Spec.randomizer, leanXMSS.Spec.Gen.randomizer, ← leanXMSS.Spec.randomizer]
    simp only [digits_eq, ih]
    rfl

theorem path_eq (sk : SecretKey) (e : ℕ) : path sk e = leanXMSS.Spec.path sk.current e := by
  simp only [path, leanXMSS.Spec.path, leanXMSS.Spec.Gen.path, leanXMSS.Spec.Gen.pathWith, wotsPk_eq,
    merkle_eq, treeNode_eq]
  rfl

theorem sign_eq (sk : SecretKey) (e : ℕ) (m : Bytes) :
    sign sk e m = leanXMSS.Spec.sign sk.current e m := by
  simp only [sign, leanXMSS.Spec.sign, leanXMSS.Spec.Gen.sign, leanXMSS.Spec.Gen.signatureBytes,
    leanXMSS.Spec.Gen.path, keccak256_eq, randomizer_eq, wotsSecrets_eq, chain_eq, path_eq, map_bind,
    map_pure]
  rfl

theorem verify_eq : verify = leanXMSS.Spec.verify := by
  funext pk e m sig
  simp only [verify, leanXMSS.Spec.verify, leanXMSS.Spec.Gen.verify, wotsPkFromSig_eq, climb_eq,
    treeNode_eq, chunks_eq]
  rfl

end Spec

end leanXMSS.Audit8bb05c9
