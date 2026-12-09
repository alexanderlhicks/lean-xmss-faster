import leanXmss

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of the scheme (`Scheme/Spec.lean`)
is not the one written here.
-/

/-! ## The headline theorems -/

/--
info: leanXmss.security : leanXmss.Model.StronglyUnforgeable leanXmss.Spec.scheme
  {leanXmss.Model.QueryKind.direct, leanXmss.Model.QueryKind.verifier} 143
-/
#guard_msgs (whitespace := lax) in
#check @leanXmss.security

/--
info: leanXmss.fixedCosts : leanXmss.Model.CostsAtMost leanXmss.Spec.scheme 1017907249152 112
-/
#guard_msgs (whitespace := lax) in
#check @leanXmss.fixedCosts

/--
info: leanXmss.signingCost : leanXmss.Model.SignsWithin leanXmss.Spec.scheme 13214386 fun q =>
  (↑q + 1) * 2⁻¹ ^ 144
-/
#guard_msgs (whitespace := lax) in
#check @leanXmss.signingCost

/--
info: leanXmss.correctness : leanXmss.Model.Correct leanXmss.Spec.scheme fun q => (↑q + 2 ^ 41) ^ 2 * 2⁻¹ ^ 508
-/
#guard_msgs (whitespace := lax) in
#check @leanXmss.correctness

/-! ## The scheme of the theorems is the one of `Scheme/Spec.lean` -/

/--
info: def leanXmss.Spec.scheme : leanXmss.Model.SignatureScheme (Vector UInt8 32) leanXmss.Spec.Bytes leanXmss.Spec.SecretKey
  (Fin (2 ^ leanXmss.Spec.H)) (Vector UInt8 leanXmss.Spec.MSG_LEN) leanXmss.Spec.Bytes :=
{ sampleSeed := $ᵗ Vector UInt8 32, generateKeys := fun seed => leanXmss.Spec.keygen seed.toList,
  sign := fun secretKey e message => leanXmss.Spec.sign secretKey (↑e) message.toList,
  verify := fun publicKey message signature => leanXmss.Spec.verify publicKey message.toList signature }
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Spec.scheme

example : leanXmss.Spec.scheme.generateKeys = fun seed ↦ leanXmss.Spec.keygen seed.toList := rfl
example : leanXmss.Spec.scheme.sign =
    fun sk (e : Fin (2 ^ leanXmss.Spec.H)) (m : Vector UInt8 leanXmss.Spec.MSG_LEN) ↦ leanXmss.Spec.sign sk e m.toList :=
  rfl
example : leanXmss.Spec.scheme.verify = fun pk m signature ↦ leanXmss.Spec.verify pk m.toList signature := rfl

/-! ## The parameters (`Scheme/Spec.lean`) -/

example : leanXmss.Spec.N = 18 := rfl
example : leanXmss.Spec.V = 72 := rfl
example : leanXmss.Spec.W = 4 := rfl
example : leanXmss.Spec.T = 147 := rfl
example : leanXmss.Spec.H = 32 := rfl
example : leanXmss.Spec.CACHED = 10 := rfl
example : leanXmss.Spec.MSG_LEN = 36 := rfl
example : leanXmss.Spec.SIG = 1894 := rfl
example : leanXmss.Spec.ATTEMPTS = 4294967296 := rfl


/-! ## The model

The random permutation model (`Model/RandomPermutationModel.lean`), stateful signature schemes over it
(`Model/SignatureScheme.lean`), correctness (`Model/Correctness.lean`), strong unforgeability
(`Model/SufCma.lean`) and the costs of the honest parties, the adaptive cost of signing included
(`Model/Costs.lean`). -/

/--
info: @[reducible] def leanXmss.Model.KeccakState : Type :=
Vector UInt64 25
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.KeccakState

/--
info: inductive leanXmss.Model.PermutationQuery : Type → Type
number of parameters: 1
constructors:
leanXmss.Model.PermutationQuery.forward : {S : Type} → S → leanXmss.Model.PermutationQuery S
leanXmss.Model.PermutationQuery.inverse : {S : Type} → S → leanXmss.Model.PermutationQuery S
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.PermutationQuery

/--
info: @[reducible] def leanXmss.Model.permutationOracleSpec : (S : Type) → OracleSpec (leanXmss.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.permutationOracleSpec

/--
info: @[reducible] def leanXmss.Model.PermutationEdges : Type → Type :=
fun S => List (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.PermutationEdges

/--
info: @leanXmss.Model.forwardLookup : {S : Type} → [DecidableEq S] → leanXmss.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanXmss.Model.forwardLookup

example {S : Type} [DecidableEq S] (x : S) : leanXmss.Model.forwardLookup ([] : leanXmss.Model.PermutationEdges S) x = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanXmss.Model.PermutationEdges S) (x : S) :
    leanXmss.Model.forwardLookup ((a, b) :: E) x = if a = x then some b else leanXmss.Model.forwardLookup E x := rfl

/--
info: @leanXmss.Model.inverseLookup : {S : Type} → [DecidableEq S] → leanXmss.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanXmss.Model.inverseLookup

example {S : Type} [DecidableEq S] (y : S) : leanXmss.Model.inverseLookup ([] : leanXmss.Model.PermutationEdges S) y = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanXmss.Model.PermutationEdges S) (y : S) :
    leanXmss.Model.inverseLookup ((a, b) :: E) y = if b = y then some a else leanXmss.Model.inverseLookup E y := rfl

/--
info: def leanXmss.Model.uniformAvoiding : {S : Type} →
  [DecidableEq S] → [Fintype S] → [SampleableType S] → List S → ProbComp S :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] excludedPoints =>
  if h : ∃ y, y ∉ excludedPoints then Subtype.val <$> ($ᵗ { y // y ∉ excludedPoints }) else $ᵗ S
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.uniformAvoiding

/--
info: def leanXmss.Model.lazyRandomPermutation : {S : Type} →
  [DecidableEq S] →
    [Fintype S] →
      [SampleableType S] →
        QueryImpl (leanXmss.Model.permutationOracleSpec S) (StateT (leanXmss.Model.PermutationEdges S) ProbComp) :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] x =>
  match x with
  | leanXmss.Model.PermutationQuery.forward x =>
    StateT.mk fun E =>
      match leanXmss.Model.forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y => (y, (x, y) :: E)) <$> leanXmss.Model.uniformAvoiding (List.map Prod.snd E)
  | leanXmss.Model.PermutationQuery.inverse y =>
    StateT.mk fun E =>
      match leanXmss.Model.inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x => (x, (x, y) :: E)) <$> leanXmss.Model.uniformAvoiding (List.map Prod.fst E)
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.lazyRandomPermutation

/--
info: def leanXmss.Model.QueryCostAtMost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.QueryCostAtMost

/--
info: @[reducible] def leanXmss.Model.RandomPermutationOracles : OracleSpec
  (ℕ ⊕ leanXmss.Model.PermutationQuery leanXmss.Model.KeccakState) :=
unifSpec + leanXmss.Model.permutationOracleSpec leanXmss.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.RandomPermutationOracles

/--
info: def leanXmss.Model.permutationCallCost : leanXmss.Model.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.permutationCallCost

/--
info: def leanXmss.Model.queryPermutation : leanXmss.Model.KeccakState →
  OracleComp leanXmss.Model.RandomPermutationOracles leanXmss.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanXmss.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.queryPermutation

/--
info: def leanXmss.Model.lazyRandomPermutationOracles : QueryImpl leanXmss.Model.RandomPermutationOracles
  (StateT (leanXmss.Model.PermutationEdges leanXmss.Model.KeccakState) ProbComp) :=
fun x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr q => leanXmss.Model.lazyRandomPermutation q
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.lazyRandomPermutationOracles

/--
info: def leanXmss.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanXmss.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanXmss.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.runWithRandomPermutation

/--
info: structure leanXmss.Model.SignatureScheme (Seed PublicKey SecretKey Index Message Signature : Type) : Type
number of parameters: 6
fields:
  leanXmss.Model.SignatureScheme.sampleSeed : ProbComp Seed
  leanXmss.Model.SignatureScheme.generateKeys : Seed →
      OracleComp leanXmss.Model.RandomPermutationOracles (PublicKey × SecretKey)
  leanXmss.Model.SignatureScheme.sign : SecretKey →
      Index → Message → OracleComp leanXmss.Model.RandomPermutationOracles (Option Signature)
  leanXmss.Model.SignatureScheme.verify : PublicKey →
      Message → Signature → OracleComp leanXmss.Model.RandomPermutationOracles Bool
constructor:
  leanXmss.Model.SignatureScheme.mk {Seed PublicKey SecretKey Index Message Signature : Type}
    (sampleSeed : ProbComp Seed)
    (generateKeys : Seed → OracleComp leanXmss.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → Index → Message → OracleComp leanXmss.Model.RandomPermutationOracles (Option Signature))
    (verify : PublicKey → Message → Signature → OracleComp leanXmss.Model.RandomPermutationOracles Bool) :
    leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.SignatureScheme

/--
info: def leanXmss.Model.correctnessGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
    OracleComp leanXmss.Model.RandomPermutationOracles (Seed × Index × Message) →
      OracleComp leanXmss.Model.RandomPermutationOracles Bool :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme adversary => do
  let __x ← adversary
  match __x with
    | (seed, index, message) => do
      let __x ← scheme.generateKeys seed
      match __x with
        | (publicKey, secretKey) => do
          let response ← scheme.sign secretKey index message
          match response with
            | some signature => scheme.verify publicKey message signature
            | none => pure false
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.correctnessGame

/--
info: def leanXmss.Model.Correct : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme failure =>
  ∀ (q : ℕ) (adversary : OracleComp leanXmss.Model.RandomPermutationOracles (Seed × Index × Message)),
    leanXmss.Model.QueryCostAtMost adversary leanXmss.Model.permutationCallCost q →
      Pr{let accepted ←
              leanXmss.Model.runWithRandomPermutation
                  (leanXmss.Model.correctnessGame scheme adversary)}[accepted = false] ≤
        failure q
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.Correct

/--
info: inductive leanXmss.Model.QueryKind : Type
number of parameters: 0
constructors:
leanXmss.Model.QueryKind.sign : leanXmss.Model.QueryKind
leanXmss.Model.QueryKind.direct : leanXmss.Model.QueryKind
leanXmss.Model.QueryKind.keygen : leanXmss.Model.QueryKind
leanXmss.Model.QueryKind.signer : leanXmss.Model.QueryKind
leanXmss.Model.QueryKind.verifier : leanXmss.Model.QueryKind
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.QueryKind

/--
info: @[reducible] def leanXmss.Model.QueryCounts : Type :=
leanXmss.Model.QueryKind → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.QueryCounts

/--
info: def leanXmss.Model.QueryCounts.single : leanXmss.Model.QueryKind → ℕ → leanXmss.Model.QueryCounts :=
fun kind n => Pi.single kind n
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.QueryCounts.single

/--
info: @[reducible] def leanXmss.Model.SigningOracle : (Index Message : Type) → Type → OracleSpec (Index × Message) :=
fun Index Message Signature => OracleSpec.ofFn fun x => Option Signature
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.SigningOracle

/--
info: def leanXmss.Model.countedOracles : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
    SecretKey →
      QueryImpl (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
        (StateT ((leanXmss.Model.SigningOracle Index Message Signature).QueryLog × leanXmss.Model.QueryCounts)
          (OracleComp leanXmss.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme secretKey x =>
  match x with
  | Sum.inl t => do
    modify fun state =>
        (state.1,
          state.2 +
            leanXmss.Model.QueryCounts.single leanXmss.Model.QueryKind.direct (leanXmss.Model.permutationCallCost t))
    liftM (OracleSpec.query t)
  | Sum.inr request => do
    let __x ←
      liftM
          (leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost (scheme.sign secretKey request.1 request.2))
    match __x with
      | (answer, calls) => do
        modify fun state =>
            (state.1 ++ [⟨request, answer⟩],
              state.2 + leanXmss.Model.QueryCounts.single leanXmss.Model.QueryKind.sign 1 +
                leanXmss.Model.QueryCounts.single leanXmss.Model.QueryKind.signer calls)
        pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.countedOracles

/--
info: @[reducible] def leanXmss.Model.NoIndexReused : {Index Message Signature : Type} →
  [DecidableEq Index] → (leanXmss.Model.SigningOracle Index Message Signature).QueryLog → Prop :=
fun {Index Message Signature} [DecidableEq Index] log => (List.map (fun entry => entry.fst.1) log).Nodup
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.NoIndexReused

/--
info: def leanXmss.Model.forgeryGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          (PublicKey →
              OracleComp
                (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
                (Message × Signature)) →
            OracleComp leanXmss.Model.RandomPermutationOracles (Bool × leanXmss.Model.QueryCounts) :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme adversary =>
  do
  let seed ← liftM scheme.sampleSeed
  let __x ← leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost (scheme.generateKeys seed)
  match __x with
    | ((publicKey, secretKey), keygenCalls) => do
      let __x ← (simulateQ (leanXmss.Model.countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
      match __x with
        | ((message, signature), log, counts) => do
          let __x ←
            leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost (scheme.verify publicKey message signature)
          match __x with
            | (verified, verifierCalls) =>
              pure
                (verified && decide (leanXmss.Model.NoIndexReused log) &&
                    decide ¬∃ entry ∈ log, entry.fst.2 = message ∧ entry.snd = some signature,
                  counts + leanXmss.Model.QueryCounts.single leanXmss.Model.QueryKind.keygen keygenCalls +
                    leanXmss.Model.QueryCounts.single leanXmss.Model.QueryKind.verifier verifierCalls)
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.forgeryGame

/--
info: def leanXmss.Model.advantage : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          (PublicKey →
              OracleComp
                (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
                (Message × Signature)) →
            ENNReal :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme adversary =>
  Pr{let result ←
        leanXmss.Model.runWithRandomPermutation (leanXmss.Model.forgeryGame scheme adversary)}[result.1 = true]
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.advantage

/--
info: def leanXmss.Model.HasQueryBound : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          Finset leanXmss.Model.QueryKind →
            (PublicKey →
                OracleComp
                  (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
                  (Message × Signature)) →
              ℕ → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme mode adversary q =>
  Pr{let result ←
          leanXmss.Model.runWithRandomPermutation
              (leanXmss.Model.forgeryGame scheme adversary)}[∑ kind ∈ mode, result.2 kind ≤ q] =
    1
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.HasQueryBound

/--
info: def leanXmss.Model.StronglyUnforgeable : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          Finset leanXmss.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme mode securityBits =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀
        (adversary :
          PublicKey →
            OracleComp (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
              (Message × Signature)),
        leanXmss.Model.HasQueryBound scheme mode adversary q →
          leanXmss.Model.advantage scheme adversary ≤ ↑q * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.StronglyUnforgeable

/--
info: def leanXmss.Model.withQueryCost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → (ι → ℕ) → OracleComp spec α → OracleComp spec (α × ℕ) :=
fun {ι} {spec} {α} cost oa =>
  OracleComp.construct (fun a => pure (a, 0))
    (fun t x next => do
      let u ← liftM (OracleSpec.query t)
      let r ← next u
      pure (r.1, cost t + r.2))
    oa
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.withQueryCost

/--
info: def leanXmss.Model.ownCalls : {Index Message : Type} →
  leanXmss.Model.RandomPermutationOracles.Domain ⊕ Index × Message → ℕ :=
fun {Index Message} x =>
  match x with
  | Sum.inl t => leanXmss.Model.permutationCallCost t
  | Sum.inr val => 0
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.ownCalls

/--
info: def leanXmss.Model.signingOracles : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
    SecretKey →
      QueryImpl (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
        (StateT (leanXmss.Model.SigningOracle Index Message Signature).QueryLog
          (OracleComp leanXmss.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme secretKey x =>
  match x with
  | Sum.inl t => liftM (OracleSpec.query t)
  | Sum.inr request => do
    let answer ← liftM (scheme.sign secretKey request.1 request.2)
    modify fun log => log ++ [⟨request, answer⟩]
    pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.signingOracles

/--
info: def leanXmss.Model.signingCostGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
      (PublicKey →
          OracleComp (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
            (Index × Message)) →
        OracleComp leanXmss.Model.RandomPermutationOracles (Bool × Option Signature × ℕ) :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← scheme.generateKeys seed
  match __x with
    | (publicKey, secretKey) => do
      let __x ← (simulateQ (leanXmss.Model.signingOracles scheme secretKey) (adversary publicKey)).run []
      match __x with
        | ((index, message), log) => do
          let __x ←
            leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost (scheme.sign secretKey index message)
          match __x with
            | (answer, calls) =>
              pure (decide (leanXmss.Model.NoIndexReused (log ++ [⟨(index, message), answer⟩])), answer, calls)
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.signingCostGame

/--
info: def leanXmss.Model.SignsWithin : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature → ℕ → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] scheme calls failure =>
  ∀ (q : ℕ)
    (adversary :
      PublicKey →
        OracleComp (leanXmss.Model.RandomPermutationOracles + leanXmss.Model.SigningOracle Index Message Signature)
          (Index × Message)),
    (∀ (publicKey : PublicKey), leanXmss.Model.QueryCostAtMost (adversary publicKey) leanXmss.Model.ownCalls q) →
      Pr{let out ←
              leanXmss.Model.runWithRandomPermutation
                  (leanXmss.Model.signingCostGame scheme
                    adversary)}[out.1 = true ∧ (out.2.1 = none ∨ calls < out.2.2)] ≤
        failure q
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.SignsWithin

/--
info: structure leanXmss.Model.CostsAtMost {Seed PublicKey SecretKey Index Message Signature : Type}
  (scheme : leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature)
  (keygenCalls verifyCalls : ℕ) : Prop
number of parameters: 9
fields:
  leanXmss.Model.CostsAtMost.keygen : ∀ (seed : Seed),
      Pr{let out ←
              leanXmss.Model.runWithRandomPermutation
                  (leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost
                    (scheme.generateKeys seed))}[keygenCalls < out.2] =
        0
  leanXmss.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
      Pr{let out ←
              leanXmss.Model.runWithRandomPermutation
                  (leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost
                    (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
        0
constructor:
  leanXmss.Model.CostsAtMost.mk {Seed PublicKey SecretKey Index Message Signature : Type}
    {scheme : leanXmss.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature}
    {keygenCalls verifyCalls : ℕ}
    (keygen :
      ∀ (seed : Seed),
        Pr{let out ←
                leanXmss.Model.runWithRandomPermutation
                    (leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost
                      (scheme.generateKeys seed))}[keygenCalls < out.2] =
          0)
    (verify :
      ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
        Pr{let out ←
                leanXmss.Model.runWithRandomPermutation
                    (leanXmss.Model.withQueryCost leanXmss.Model.permutationCallCost
                      (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
          0) :
    leanXmss.Model.CostsAtMost scheme keygenCalls verifyCalls
-/
#guard_msgs (whitespace := lax) in
#print leanXmss.Model.CostsAtMost


/-! ## The kernel checks every proof

The command fails if the options of `lakefile.toml`, or the command line, turn the kernel's type checking
off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
