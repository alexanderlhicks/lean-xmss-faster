module

public import Proof.Spec.Costs

@[expose] public section

/-!
# Reference specialization and maps of monads

The specialization equalities connect the reference algorithms to the reviewed oracle spec.
A map of monads that keeps `pure` and `>>=` commutes with the algorithms.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec.Gen

open HashSig (XofRead)

abbrev shake := Spec.oracleShake

theorem merkle_eq (P : Bytes) (first height : Nat) (leaves : List Bytes) :
    Spec.merkle (Spec.treeNode P) first height leaves = merkle (treeNode keccak256 P) first height leaves := rfl

theorem randomizerTries_eq (P root : Bytes) (e : Nat) (m : Bytes) (R0 attempts c : Nat) :
    Spec.randomizerTries P root e m R0 attempts c =
      randomizerTries keccak256 P root e m R0 attempts c := rfl

theorem keygen_eq (S : Bytes) : Spec.keygen S = keygen keccak256 shake S := rfl

theorem path_eq (sk : SecretKey) (e : Nat) : Spec.path sk e = path keccak256 shake sk e := rfl

theorem signTries_eq (sk : SecretKey) (e : Nat) (m : Bytes) :
    Spec.signTries sk e m = signTries keccak256 shake sk e m := rfl

theorem verify_eq (pk : Bytes) (e : Nat) (m sig : Bytes) :
    Spec.verify pk e m sig = verify keccak256 pk e m sig := rfl

/-- Forgetting the attempt count gives the reviewed signer. -/
theorem sign_eq (sk : SecretKey) (e : Nat) (m : Bytes) :
    Spec.sign sk e m = Prod.fst <$> signTries keccak256 shake sk e m :=
  (Spec.signTries_fst sk e m).symm

/-! ### Maps of monads -/

/-- A map of monads preserves pure values and binds. -/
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

theorem randomizer (P root : Bytes) (e : Nat) (m : Bytes) (R0 : Nat) : ∀ attempts c,
    φ.app (Gen.randomizer kh P root e m R0 attempts c) =
      Gen.randomizer (kh') P root e m R0 attempts c
  | 0, _ => by simp only [Gen.randomizer, φ.app_pure]
  | attempts + 1, c => by
    simp only [Gen.randomizer, φ.app_bind, digits, app_ite, φ.app_pure,
      randomizer P root e m R0 attempts (c + 1)]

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

theorem signatureBytes (c h : Nat) (sk : SecretKey) (e : Nat) (R : Bytes) (x : List Nat) :
    φ.app (Gen.signatureBytes kh sh c h sk e R x) = Gen.signatureBytes (kh') (sh') c h sk e R x := by
  simp only [Gen.signatureBytes, φ.app_bind, wotsSecrets, app_mapM, chain, pathWith, φ.app_pure]

theorem sign (sk : SecretKey) (e : Nat) (m : Bytes) :
    φ.app (Gen.sign kh sh sk e m) = Gen.sign (kh') (sh') sk e m := by
  unfold Gen.sign
  simp only [app_ite, φ.app_bind, φ.app_pure, randomizer]
  split
  · rfl
  · refine bind_congr fun o ↦ ?_
    refine bind_congr fun answer ↦ ?_
    rcases answer with _ | ⟨R, ds⟩
    · exact φ.app_pure _
    · simp only [app_map, signatureBytes]

theorem signTriesWith (A c h B : ℕ) (sk : SecretKey) (e : ℕ) (m : Bytes) :
    φ.app (Gen.signTriesWith kh sh A c h B sk e m) =
      Gen.signTriesWith (kh') (sh') A c h B sk e m := by
  unfold Gen.signTriesWith Gen.signatureBytes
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
