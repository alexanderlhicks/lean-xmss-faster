module

public import Proof.Costs.Main

@[expose] public section

/-!
# The scheme over any hash

The algorithms of `Scheme/Spec.lean`, written over any monad `M` and any hash `kh : Bytes → M Bytes`
(`Gen`): with `M` the model's computations and `kh` Keccak-256 over `π` they are the specification's
algorithms (`keygen_eq`, `signTries_eq`, `verify_eq`); with `M` the computations that query a hash
oracle they are the hash-oracle form of the random-oracle steps; with `M = Id` they are the scheme
under a fixed permutation. A map of monads that keeps `pure` and `>>=` commutes with every algorithm
(`MonadMap`, `MonadMap.keygen`, …), which relates the three.
-/

open OracleComp OracleSpec

namespace leanXmss.Spec.Gen

section Algorithms

variable {M : Type → Type} [Monad M] (kh : Bytes → M Bytes)

def th (P address x : Bytes) : M Bytes :=
  (·.take N) <$> kh (pad P ++ address ++ x)

def schemeSeed (seed : Bytes) : M Bytes := kh (TAG ++ seed)

def parameter (S : Bytes) : M Bytes :=
  th kh (List.replicate N 0) (adrs PARAMETER 0 0) (S ++ le 4 0 ++ le 4 (2 ^ H - 1))

def secret (P S : Bytes) (e i : ℕ) : M Bytes := th kh P (adrs PRF i e) S

def chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) : M Bytes :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ th kh P (adrs CHAIN 0 e j) (pad value ++ le 16 i)) value

def leaf (P : Bytes) (e : ℕ) (ends : List Bytes) : M Bytes :=
  th kh P (adrs LEAF 0 e) (ends.flatMap pad)

def wotsPk (P S : Bytes) (e : ℕ) : M Bytes := do
  let ends ← (List.range V).mapM fun i ↦ do chain kh P e i (← secret kh P S e i) 0 (W - 1)
  leaf kh P e ends

def digest (P : Bytes) (e : ℕ) (m R : Bytes) : M Bytes :=
  th kh P (adrs MESSAGE 0 e) (m ++ pad R)

def node (P : Bytes) (z j : ℕ) (left right : Bytes) : M Bytes :=
  th kh P (adrs NODE z j) (pad left ++ pad right)

def merkle (P : Bytes) (first : ℕ) : (height : ℕ) → List Bytes → M (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle P first height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun j ↦
        node kh P (height + 1) (first / 2 ^ (height + 1) + j) (low.getD (2 * j) [])
          (low.getD (2 * j + 1) [])
      pure (levels ++ [high])

def climb (P value : Bytes) (e : ℕ) (path : List Bytes) : M Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    if e / 2 ^ z % 2 = 0 then node kh P (z + 1) (e / 2 ^ (z + 1)) value sibling
    else node kh P (z + 1) (e / 2 ^ (z + 1)) sibling value) value

/-- Key generation over `n` one-time keys, a tree of height `h`, the levels from `c` up kept (the
scheme's: `2^H`, `H`, `CACHED`). -/
def keygenWith (n h c : ℕ) (seed : Bytes) : M (Bytes × SecretKey) := do
  let S ← schemeSeed kh seed
  let P ← parameter kh S
  let leaves ← (List.range n).mapM fun e ↦ wotsPk kh P S e
  let levels ← merkle kh P 0 h leaves
  let root := (levels.getD h []).getD 0 []
  pure (root ++ P, ⟨S, P, root, levels.drop c⟩)

def keygen (seed : Bytes) : M (Bytes × SecretKey) := keygenWith kh (2 ^ H) H CACHED seed

def searchTries (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → M (Option (Bytes × List ℕ) × ℕ)
  | 0, _ => pure (none, 0)
  | attempts + 1, c => do
      let R := le N ((R0 + c) % 2 ^ (8 * N))
      let x := digits (← digest kh P e m R)
      if x.sum = T then pure (some (R, x), 1)
      else (fun r ↦ (r.1, r.2 + 1)) <$> searchTries P e m R0 attempts (c + 1)

/-- The path, the levels below `c` rebuilt, in a tree of height `h` (the scheme's: `CACHED`,
`H`). -/
def pathWith (c h : ℕ) (sk : SecretKey) (e : ℕ) : M (List Bytes) := do
  let first := e / 2 ^ c * 2 ^ c
  let leaves ← (List.range (2 ^ c)).mapM fun j ↦ wotsPk kh sk.P sk.S (first + j)
  let lower ← merkle kh sk.P first c leaves
  pure ((List.range h).map fun z ↦
    if z < c then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - c) []).getD ((e / 2 ^ z).xor 1) [])

def path (sk : SecretKey) (e : ℕ) : M (List Bytes) := pathWith kh CACHED H sk e

/-- The signer with `A` attempts, the path of `pathWith c h`, leaf indices below `B` (the scheme's:
`ATTEMPTS`, `CACHED`, `H`, `2^H`). -/
def signTriesWith (A c h B : ℕ) (sk : SecretKey) (e : ℕ) (m : Bytes) : M (Option Bytes × ℕ) := do
  if m.length ≠ MSG_LEN ∨ B ≤ e then pure (none, 0) else do
    let R0 ← ofLe <$> th kh sk.P (adrs RANDOMIZER 0 e) (sk.S ++ m)
    let r ← searchTries kh sk.P e m R0 A 0
    match r with
    | (none, tries) => pure (none, tries)
    | (some (R, x), tries) => do
      let values ← (List.range V).mapM fun i ↦ do
        chain kh sk.P e i (← secret kh sk.P sk.S e i) 0 (x.getD i 0)
      let path ← pathWith kh c h sk e
      pure (some (le 4 e ++ R ++ values.flatten ++ path.flatten), tries)

def signTries (sk : SecretKey) (e : ℕ) (m : Bytes) : M (Option Bytes × ℕ) :=
  signTriesWith kh ATTEMPTS CACHED H (2 ^ H) sk e m

def verify (pk m sig : Bytes) : M Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let root := pk.take N
    let P := pk.drop N
    let e := ofLe (sig.take 4)
    let x := digits (← digest kh P e m ((sig.drop 4).take N))
    if x.sum ≠ T then pure false else do
      let values := chunks ((sig.drop (4 + N)).take (V * N)) N
      let ends ← values.zipIdx.mapM fun (value, i) ↦ chain kh P e i value (x.getD i 0) (W - 1)
      let top ← climb kh P (← leaf kh P e ends) e (chunks (sig.drop (4 + N + V * N)) N)
      pure (top == root)

end Algorithms

/-! ### The specification is the scheme over Keccak-256 -/

theorem merkle_eq (P : Bytes) (first : ℕ) :
    ∀ height leaves, Spec.merkle P first height leaves = merkle keccak256 P first height leaves
  | 0, _ => rfl
  | height + 1, leaves => by
    rw [Spec.merkle, merkle, merkle_eq P first height leaves]
    rfl

theorem searchTries_eq (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ attempts c, Spec.searchTries P e m R0 attempts c =
      searchTries keccak256 P e m R0 attempts c
  | 0, _ => rfl
  | attempts + 1, c => by
    rw [Spec.searchTries, searchTries]
    simp only [searchTries_eq P e m R0 attempts (c + 1)]
    rfl

theorem keygen_eq (seed : Bytes) : Spec.keygen seed = keygen keccak256 seed := by
  unfold Spec.keygen keygen keygenWith
  simp only [merkle_eq]
  rfl

theorem path_eq (sk : SecretKey) (e : ℕ) : Spec.path sk e = path keccak256 sk e := by
  unfold Spec.path path pathWith
  simp only [merkle_eq]
  rfl

theorem signTries_eq (sk : SecretKey) (e : ℕ) (m : Bytes) :
    Spec.signTries sk e m = signTries keccak256 sk e m := by
  unfold Spec.signTries signTries signTriesWith
  simp only [searchTries_eq, path_eq]
  rfl

theorem verify_eq (pk m sig : Bytes) : Spec.verify pk m sig = verify keccak256 pk m sig := rfl

/-! ### Bytes -/

theorem ofLe_le : ∀ (w x : ℕ), ofLe (le w x) = x % 256 ^ w
  | 0, x => by simp [ofLe, le, Nat.mod_one]
  | w + 1, x => by
    have hle : le (w + 1) x = (x / 256 ^ 0).toUInt8 :: le w (x / 256) := by
      simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]
    rw [hle]
    change (x / 256 ^ 0).toUInt8.toNat + 256 * ofLe (le w (x / 256)) = _
    rw [ofLe_le w (x / 256), pow_succ', Nat.mod_mul, pow_zero, Nat.div_one]
    simp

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

variable (kh : Bytes → M Bytes)

theorem th (P address x : Bytes) :
    φ.app (Gen.th kh P address x) = Gen.th (fun d ↦ φ.app (kh d)) P address x := by
  simp only [Gen.th, app_map]

theorem chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) :
    φ.app (Gen.chain kh P e i value start stop) =
      Gen.chain (fun d ↦ φ.app (kh d)) P e i value start stop := by
  simp only [Gen.chain, app_foldlM, th]

theorem wotsPk (P S : Bytes) (e : ℕ) :
    φ.app (Gen.wotsPk kh P S e) = Gen.wotsPk (fun d ↦ φ.app (kh d)) P S e := by
  simp only [Gen.wotsPk, Gen.secret, Gen.leaf, φ.app_bind, app_mapM, th, chain]

theorem node (P : Bytes) (z j : ℕ) (left right : Bytes) :
    φ.app (Gen.node kh P z j left right) = Gen.node (fun d ↦ φ.app (kh d)) P z j left right := by
  simp only [Gen.node, th]

theorem merkle (P : Bytes) (first : ℕ) : ∀ height leaves,
    φ.app (Gen.merkle kh P first height leaves) =
      Gen.merkle (fun d ↦ φ.app (kh d)) P first height leaves
  | 0, _ => by simp only [Gen.merkle, φ.app_pure]
  | height + 1, leaves => by
    simp only [Gen.merkle, φ.app_bind, φ.app_pure, app_mapM, node, merkle P first height leaves]

theorem climb (P value : Bytes) (e : ℕ) (path : List Bytes) :
    φ.app (Gen.climb kh P value e path) = Gen.climb (fun d ↦ φ.app (kh d)) P value e path := by
  simp only [Gen.climb, app_foldlM, app_ite, node]

theorem keygenWith (n h c : ℕ) (seed : Bytes) :
    φ.app (Gen.keygenWith kh n h c seed) = Gen.keygenWith (fun d ↦ φ.app (kh d)) n h c seed := by
  simp only [Gen.keygenWith, Gen.schemeSeed, Gen.parameter, φ.app_bind, φ.app_pure, app_mapM, th,
    wotsPk, merkle]

theorem keygen (seed : Bytes) :
    φ.app (Gen.keygen kh seed) = Gen.keygen (fun d ↦ φ.app (kh d)) seed :=
  keygenWith φ kh _ _ _ seed

theorem searchTries (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) : ∀ attempts c,
    φ.app (Gen.searchTries kh P e m R0 attempts c) =
      Gen.searchTries (fun d ↦ φ.app (kh d)) P e m R0 attempts c
  | 0, _ => by simp only [Gen.searchTries, φ.app_pure]
  | attempts + 1, c => by
    simp only [Gen.searchTries, Gen.digest, φ.app_bind, app_ite, φ.app_pure, app_map, th,
      searchTries P e m R0 attempts (c + 1)]

theorem pathWith (c h : ℕ) (sk : SecretKey) (e : ℕ) :
    φ.app (Gen.pathWith kh c h sk e) = Gen.pathWith (fun d ↦ φ.app (kh d)) c h sk e := by
  simp only [Gen.pathWith, φ.app_bind, φ.app_pure, app_mapM, wotsPk, merkle]

theorem signTriesWith (A c h B : ℕ) (sk : SecretKey) (e : ℕ) (m : Bytes) :
    φ.app (Gen.signTriesWith kh A c h B sk e m) =
      Gen.signTriesWith (fun d ↦ φ.app (kh d)) A c h B sk e m := by
  unfold Gen.signTriesWith
  rw [app_ite, φ.app_pure, φ.app_bind, app_map, th]
  congr 1
  refine bind_congr fun R0 ↦ ?_
  rw [φ.app_bind, searchTries]
  refine bind_congr fun r ↦ ?_
  rcases r with ⟨_ | ⟨R, x⟩, tries⟩
  · exact φ.app_pure _
  · simp only [φ.app_bind, φ.app_pure, app_mapM, Gen.secret, th, chain, pathWith]

theorem signTries (sk : SecretKey) (e : ℕ) (m : Bytes) :
    φ.app (Gen.signTries kh sk e m) = Gen.signTries (fun d ↦ φ.app (kh d)) sk e m :=
  signTriesWith φ kh _ _ _ _ sk e m

theorem verify (pk m sig : Bytes) :
    φ.app (Gen.verify kh pk m sig) = Gen.verify (fun d ↦ φ.app (kh d)) pk m sig := by
  unfold Gen.verify
  simp only [app_ite, φ.app_pure, φ.app_bind, Gen.digest, Gen.leaf, th, app_mapM, chain, climb]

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

end leanXmss.Spec.Gen
