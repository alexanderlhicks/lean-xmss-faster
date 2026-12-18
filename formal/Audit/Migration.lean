module

public import Audit.Pin3b90ffe.Spec
public import Scheme.Spec
public import Proof.Spec.Lists
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The specification is the audited one

`Audit/Pin3b90ffe/` holds the scheme's three files as they are at upstream commit `3b90ffe`, the
160-bit specification. The theorems
below show that the specification of this tree computes exactly what the audited one computes, query by
query: key generation, the path, signing and verification. The audited secret key is a structure of
its own with the same fields (`StatementsCheck.lean` prints both), carried over by `SecretKey.current`.
-/

open OracleComp

namespace leanXMSS.Audit3b90ffe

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
  ⟨sk.S, sk.P, sk.prf, sk.root, sk.b, sk.upper⟩

/-! ### The algorithms -/

theorem chunks_eq (xs : Bytes) (n : ℕ) : chunks xs n = leanXMSS.Spec.chunks xs n :=
  (leanXMSS.Spec.chunks_eq_toChunks xs n).symm

theorem merkle_eq (node : ℕ → ℕ → Bytes → Perm Bytes) (first height : ℕ) (leaves : List Bytes) :
    merkle node first height leaves = leanXMSS.Spec.merkle node first height leaves := by
  induction height with
  | zero => rfl
  | succ height ih =>
    rw [merkle, leanXMSS.Spec.merkle, ih]

theorem th_eq : th = leanXMSS.Spec.th := by
  funext P address x
  simp only [th, leanXMSS.Spec.th, keccak256_eq]
  rfl

theorem chain_eq : chain = leanXMSS.Spec.chain := by
  funext P e i value start stop
  simp only [chain, leanXMSS.Spec.chain, th_eq]
  rfl

theorem digits_eq : digits = leanXMSS.Spec.digits := by
  funext P root e m R
  simp only [digits, leanXMSS.Spec.digits, keccak256_eq]
  rfl

theorem secrets_eq : secrets = leanXMSS.Spec.secrets := by
  funext P S count address
  simp only [secrets, leanXMSS.Spec.secrets, shake256_eq, chunks_eq]
  rfl

theorem wotsSecrets_eq : wotsSecrets = leanXMSS.Spec.wotsSecrets := by
  funext P S e
  simp only [wotsSecrets, secrets, leanXMSS.Spec.wotsSecrets, shake256_eq, chunks_eq]
  rfl

theorem treeNode_eq : treeNode = leanXMSS.Spec.treeNode := by
  funext P z j x
  simp only [treeNode, leanXMSS.Spec.treeNode, th_eq]
  rfl

theorem wotsPk_eq : wotsPk = leanXMSS.Spec.wotsPk := by
  funext P S e
  simp only [wotsPk, leanXMSS.Spec.wotsPk, wotsSecrets_eq, chain_eq, th_eq]
  rfl

theorem wotsPkFromSig_eq : wotsPkFromSig = leanXMSS.Spec.wotsPkFromSig := by
  funext P root e m R values
  simp only [wotsPkFromSig, leanXMSS.Spec.wotsPkFromSig, digits_eq,
    chunks_eq, chain_eq, th_eq]
  rfl

theorem climb_eq : climb = leanXMSS.Spec.climb := rfl

/-! ### Key generation, signing, verification -/

theorem surrogate_eq : surrogate = leanXMSS.Spec.surrogate := by
  funext P S z
  simp only [surrogate, secrets, leanXMSS.Spec.surrogate, leanXMSS.Spec.secrets, shake256_eq, chunks_eq, Functor.map_map]
  rfl

theorem spine_eq (P S : Bytes) (z : ℕ) (top : Bytes) (k : ℕ) :
    spine P S z top k = leanXMSS.Spec.spine P S z top k := by
  induction k generalizing z top with
  | zero => rfl
  | succ k ih =>
    rw [spine, leanXMSS.Spec.spine]
    simp only [surrogate_eq, treeNode_eq, ih]

theorem keygen_eq (S : Bytes) (b : ℕ) :
    (fun r ↦ (r.1, r.2.current)) <$> keygen S b = leanXMSS.Spec.keygen S b := by
  simp only [keygen, leanXMSS.Spec.keygen, shake256_eq, wotsPk_eq, merkle_eq, treeNode_eq, spine_eq, map_bind,
    map_pure, SecretKey.current]
  rfl

theorem randomizer_eq (P root : Bytes) (e : ℕ) (m : Bytes) (R0 attempts c : ℕ) :
    randomizer P root e m R0 attempts c = leanXMSS.Spec.randomizer P root e m R0 attempts c := by
  induction attempts generalizing c with
  | zero => rfl
  | succ attempts ih =>
    rw [randomizer, leanXMSS.Spec.randomizer]
    simp only [digits_eq, ih]
    rfl

theorem path_eq (sk : SecretKey) (e : ℕ) : path sk e = leanXMSS.Spec.path sk.current e := by
  simp only [path, leanXMSS.Spec.path, wotsPk_eq, merkle_eq, treeNode_eq]
  rfl

theorem sign_eq (sk : SecretKey) (e : ℕ) (m : Bytes) :
    sign sk e m = leanXMSS.Spec.sign sk.current e m := by
  simp only [sign, leanXMSS.Spec.sign, keccak256_eq, randomizer_eq, wotsSecrets_eq, chain_eq, path_eq, map_bind,
    map_pure]
  rfl

theorem verify_eq : verify = leanXMSS.Spec.verify := by
  funext pk m sig
  simp only [verify, leanXMSS.Spec.verify, wotsPkFromSig_eq, climb_eq,
    treeNode_eq, chunks_eq]
  rfl

end Spec

end leanXMSS.Audit3b90ffe
