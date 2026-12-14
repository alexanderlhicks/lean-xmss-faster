module

public import Proof.Spec.Costs
public import Proof.Spec.Lists
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# Reference specialization and maps of monads

The specialization equalities connect the reference algorithms to the reviewed oracle spec.
A map of monads that keeps `pure` and `>>=` commutes with the algorithms.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec.Gen

open HashSig (XofRead)

theorem referenceChunks_eq_toChunks {α : Type} (xs : List α) (n : Nat) :
    referenceChunks xs n = xs.toChunks n := by
  match xs, n with
  | [], n => simp [referenceChunks, List.toChunks]
  | x :: tail, 0 => simp [referenceChunks, List.toChunks]
  | x :: tail, n + 1 =>
    have h := leanXMSS.Spec.toChunks_eq_cons (n + 1) (Nat.succ_pos n) (x :: tail) (by simp)
    rw [h, referenceChunks]
    simp only [List.take_succ_cons, List.drop_succ_cons]
    rw [referenceChunks_eq_toChunks (tail.drop n) (n + 1)]
termination_by xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  exact Nat.lt_succ_of_le (Nat.sub_le _ _)

theorem referenceChunks_eq_chunks (xs : Bytes) (n : Nat) :
    referenceChunks xs n = Spec.chunks xs n :=
  referenceChunks_eq_toChunks xs n

/-! ### The specification is the scheme over Keccak-256 and SHAKE256 -/

/-- SHAKE256 over `π`, read to the length of a call. -/
def shake (d : Bytes) (k : XofRead) : Perm Bytes := shake256 d k.bytes

theorem merkle_eq (P : Bytes) (first : ℕ) :
    ∀ height leaves, Spec.merkle (Spec.treeNode P) first height leaves =
      merkle (treeNode keccak256 P) first height leaves
  | 0, _ => rfl
  | height + 1, leaves => by
    rw [Spec.merkle, merkle, merkle_eq P first height leaves]
    rfl

theorem randomizerTries_eq (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ attempts c, Spec.randomizerTries P root e m R0 attempts c =
      randomizerTries keccak256 P root e m R0 attempts c
  | 0, _ => rfl
  | attempts + 1, c => by
    rw [Spec.randomizerTries, randomizerTries]
    simp only [randomizerTries_eq P root e m R0 attempts (c + 1)]
    rfl

private theorem wotsSecrets_migration (P S : Bytes) (e : Nat) :
    Spec.wotsSecrets P S e = wotsSecrets shake P S e := by
  simp only [Spec.wotsSecrets, Spec.secrets, wotsSecrets, chunks, referenceChunks_eq_toChunks]
  rfl

private theorem wotsPk_migration (P S : Bytes) (e : Nat) :
    Spec.wotsPk P S e = wotsPk keccak256 shake P S e := by
  unfold Spec.wotsPk wotsPk
  rw [wotsSecrets_migration]
  rfl

private theorem wotsPkFromSig_migration (P root : Bytes) (e : Nat) (m R values : Bytes) :
    Spec.wotsPkFromSig P root e m R values = wotsPkFromSig keccak256 P root e m R values := by
  simp only [Spec.wotsPkFromSig, wotsPkFromSig, chunks, referenceChunks_eq_toChunks]
  rfl

theorem keygen_eq (S : Bytes) : Spec.keygen S = keygen keccak256 shake S := by
  unfold Spec.keygen keygen keygenWith
  simp only [merkle_eq, wotsPk_migration]
  rfl

theorem path_eq (sk : SecretKey) (e : ℕ) : Spec.path sk e = path keccak256 shake sk e := by
  unfold Spec.path path pathWith
  simp only [merkle_eq, wotsPk_migration]

theorem signTries_eq (sk : SecretKey) (e : ℕ) (m : Bytes) :
    Spec.signTries sk e m = signTries keccak256 shake sk e m := by
  unfold Spec.signTries signTries signTriesWith
  simp only [randomizerTries_eq, path_eq, wotsSecrets_migration]
  rfl

theorem verify_eq (pk : Bytes) (e : ℕ) (m sig : Bytes) :
    Spec.verify pk e m sig = verify keccak256 pk e m sig := by
  simp only [Spec.verify, verify, wotsPkFromSig_migration, chunks, referenceChunks_eq_toChunks]
  rfl

/-- The reviewed signer is the reference signer with the count erased. -/
theorem sign_eq (sk : SecretKey) (e : Nat) (m : Bytes) :
    Spec.sign sk e m = Prod.fst <$> signTries keccak256 shake sk e m := by
  rw [← signTries_eq, Spec.signTries_fst]

/-! ### Maps of monads -/

/-- A map of monads: it keeps `pure` and `>>=`. -/
structure MonadMap (M M' : Type → Type) [Monad M] [Monad M'] where
  app : ∀ {α : Type}, M α → M' α
  app_pure : ∀ {α : Type} (a : α), app (pure a) = pure a
  app_bind : ∀ {α β : Type} (x : M α) (f : α → M β), app (x >>= f) = app x >>= fun a ↦ app (f a)

namespace MonadMap

variable {M M' : Type → Type} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M']
  (φ : MonadMap M M') {α β γ : Type}

theorem app_map (f : α → β) (x : M α) : φ.app (f <$> x) = f <$> φ.app x := by
  rw [← bind_pure_comp, φ.app_bind, ← bind_pure_comp]
  simp only [φ.app_pure]

theorem app_mapM (f : α → M β) : ∀ l : List α, φ.app (l.mapM f) = l.mapM fun a ↦ φ.app (f a)
  | [] => by simp only [List.mapM_nil, φ.app_pure]
  | a :: l => by
    simp only [List.mapM_cons, φ.app_bind, φ.app_pure, app_mapM f l]

omit [LawfulMonad M] [LawfulMonad M'] in
theorem app_foldlM (f : β → α → M β) : ∀ (l : List α) (b : β),
    φ.app (l.foldlM f b) = l.foldlM (fun b a ↦ φ.app (f b a)) b
  | [], b => by simp only [List.foldlM_nil, φ.app_pure]
  | a :: l, b => by
    simp only [List.foldlM_cons, φ.app_bind, app_foldlM f l]

omit [LawfulMonad M] [LawfulMonad M'] in
theorem app_ite (p : Prop) [Decidable p] (x y : M α) :
    φ.app (if p then x else y) = if p then φ.app x else φ.app y := by
  split <;> rfl

variable (kh : Bytes → M Bytes) (sh : Bytes → XofRead → M Bytes)

local notation "kh'" => fun d ↦ φ.app (kh d)
local notation "sh'" => fun d k ↦ φ.app (sh d k)

theorem th (P address x : Bytes) :
    φ.app (Gen.th kh P address x) = Gen.th (kh') P address x := by
  simp only [Gen.th, app_map]

theorem chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) :
    φ.app (Gen.chain kh P e i value start stop) = Gen.chain (kh') P e i value start stop := by
  simp only [Gen.chain, app_foldlM, th]

theorem digits (P root : Bytes) (e : ℕ) (m R : Bytes) :
    φ.app (Gen.digits kh P root e m R) = Gen.digits (kh') P root e m R := by
  simp only [Gen.digits, φ.app_bind, φ.app_pure]

theorem wotsSecrets (P S : Bytes) (e : ℕ) :
    φ.app (Gen.wotsSecrets sh P S e) = Gen.wotsSecrets (sh') P S e := by
  simp only [Gen.wotsSecrets, app_map]

theorem wotsPk (P S : Bytes) (e : ℕ) :
    φ.app (Gen.wotsPk kh sh P S e) = Gen.wotsPk (kh') (sh') P S e := by
  simp only [Gen.wotsPk, φ.app_bind, app_mapM, th, chain, wotsSecrets]

theorem wotsPkFromSig (P root : Bytes) (e : ℕ) (m R values : Bytes) :
    φ.app (Gen.wotsPkFromSig kh P root e m R values) =
      Gen.wotsPkFromSig (kh') P root e m R values := by
  simp only [Gen.wotsPkFromSig, φ.app_bind, digits, app_ite, φ.app_pure, app_mapM, chain, app_map,
    th]

theorem merkle (node : ℕ → ℕ → Bytes → M Bytes) (first : ℕ) : ∀ height leaves,
    φ.app (Gen.merkle node first height leaves) =
      Gen.merkle (fun z j x ↦ φ.app (node z j x)) first height leaves
  | 0, _ => by simp only [Gen.merkle, φ.app_pure]
  | height + 1, leaves => by
    simp only [Gen.merkle, φ.app_bind, φ.app_pure, app_mapM, merkle node first height leaves]

theorem treeNode (P : Bytes) :
    (fun z j x ↦ φ.app (Gen.treeNode kh P z j x)) = Gen.treeNode (kh') P := by
  funext z j x
  exact th φ kh _ _ _

theorem climb (node : ℕ → ℕ → Bytes → M Bytes) (value : Bytes) (e : ℕ) (path : List Bytes) :
    φ.app (Gen.climb node value e path) = Gen.climb (fun z j x ↦ φ.app (node z j x)) value e path := by
  simp only [Gen.climb, app_foldlM]

theorem keygenWith (n h c : ℕ) (S : Bytes) :
    φ.app (Gen.keygenWith kh sh n h c S) = Gen.keygenWith (kh') (sh') n h c S := by
  simp only [Gen.keygenWith, φ.app_bind, φ.app_pure, app_mapM, wotsPk, merkle, treeNode]

theorem keygen (S : Bytes) : φ.app (Gen.keygen kh sh S) = Gen.keygen (kh') (sh') S :=
  keygenWith φ kh sh _ _ _ S

theorem randomizerTries (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) : ∀ attempts c,
    φ.app (Gen.randomizerTries kh P root e m R0 attempts c) =
      Gen.randomizerTries (kh') P root e m R0 attempts c
  | 0, _ => by simp only [Gen.randomizerTries, φ.app_pure]
  | attempts + 1, c => by
    simp only [Gen.randomizerTries, φ.app_bind, digits, app_ite, φ.app_pure, app_map,
      randomizerTries P root e m R0 attempts (c + 1)]

theorem pathWith (c h : ℕ) (sk : SecretKey) (e : ℕ) :
    φ.app (Gen.pathWith kh sh c h sk e) = Gen.pathWith (kh') (sh') c h sk e := by
  simp only [Gen.pathWith, φ.app_bind, φ.app_pure, app_mapM, wotsPk, merkle, treeNode]

theorem signTriesWith (A c h B : ℕ) (sk : SecretKey) (e : ℕ) (m : Bytes) :
    φ.app (Gen.signTriesWith kh sh A c h B sk e m) =
      Gen.signTriesWith (kh') (sh') A c h B sk e m := by
  unfold Gen.signTriesWith
  rw [app_ite, φ.app_pure, φ.app_bind]
  congr 1
  refine bind_congr fun o ↦ ?_
  rw [φ.app_bind, randomizerTries]
  refine bind_congr fun r ↦ ?_
  rcases r with ⟨_ | ⟨R, x⟩, tries⟩
  · exact φ.app_pure _
  · simp only [φ.app_bind, φ.app_pure, app_mapM, wotsSecrets, chain, pathWith]

theorem signTries (sk : SecretKey) (e : ℕ) (m : Bytes) :
    φ.app (Gen.signTries kh sh sk e m) = Gen.signTries (kh') (sh') sk e m :=
  signTriesWith φ kh sh _ _ _ _ sk e m

theorem verify (pk : Bytes) (e : ℕ) (m sig : Bytes) :
    φ.app (Gen.verify kh pk e m sig) = Gen.verify (kh') pk e m sig := by
  unfold Gen.verify
  simp only [app_ite, φ.app_pure, φ.app_bind, wotsPkFromSig]
  congr 1
  refine bind_congr fun leaf ↦ ?_
  rcases leaf with _ | leaf
  · exact φ.app_pure _
  · simp only [φ.app_bind, φ.app_pure, climb, treeNode]

end MonadMap

/-- `simulateQ` is a map of monads. -/
noncomputable def simulateMap {ι : Type} {spec : OracleSpec ι} {M' : Type → Type} [Monad M']
    [LawfulMonad M'] (impl : QueryImpl spec M') : MonadMap (OracleComp spec) M' where
  app x := simulateQ impl x
  app_pure a := simulateQ_pure impl a
  app_bind x f := simulateQ_bind impl x f

/-- `pure` from `Id` is a map of monads. -/
def pureMap (M' : Type → Type) [Monad M'] [LawfulMonad M'] : MonadMap Id M' where
  app x := pure x.run
  app_pure _ := rfl
  app_bind x f := by simp

end leanXMSS.Spec.Gen
