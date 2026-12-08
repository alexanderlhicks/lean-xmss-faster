module

public import Proof.Spec.Fixed
public import Scheme.Spec

@[expose] public section

/-!
# The spec under a fixed permutation

Every algorithm of `Scheme/Spec.lean` draws no coin: under an implementation that answers `π` by a
fixed permutation `σ` it returns its value `runFixed σ` with certainty.
-/

open OracleComp OracleSpec

namespace leanXmss.Spec

open Model

variable {σ : Equiv.Perm KeccakState} {impl : QueryImpl RandomPermutationOracles ProbComp}
  (h : Answers σ impl)
include h

theorem fixed_keccak256 (data : Bytes) : Fixed σ impl (keccak256 data) :=
  .map _ (fixed_keccak256With h data)

theorem fixed_th (P address x : Bytes) : Fixed σ impl (th P address x) :=
  .map _ (fixed_keccak256 h _)

theorem fixed_chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) :
    Fixed σ impl (chain P e i value start stop) :=
  .foldlM _ fun _ _ _ ↦ fixed_th h _ _ _

theorem fixed_wotsPk (P S : Bytes) (e : ℕ) : Fixed σ impl (wotsPk P S e) :=
  .bind (.mapM fun _ _ ↦ .bind (fixed_th h _ _ _) fun _ ↦ fixed_chain h _ _ _ _ _ _)
    fun _ ↦ fixed_th h _ _ _

theorem fixed_merkle (P : Bytes) (first : ℕ) :
    ∀ (height : ℕ) (leaves : List Bytes), Fixed σ impl (merkle P first height leaves)
  | 0, _ => .pure _
  | height + 1, leaves => .bind (fixed_merkle P first height leaves) fun _ ↦
      .bind (.mapM fun _ _ ↦ fixed_th h _ _ _) fun _ ↦ .pure _

theorem fixed_climb (P value : Bytes) (e : ℕ) (path : List Bytes) :
    Fixed σ impl (climb P value e path) :=
  .foldlM _ fun _ _ _ ↦ .ite _ (fun _ ↦ fixed_th h _ _ _) fun _ ↦ fixed_th h _ _ _

theorem fixed_keygen (seed : Bytes) : Fixed σ impl (keygen seed) :=
  .bind (fixed_keccak256 h _) fun _ ↦ .bind (fixed_th h _ _ _) fun _ ↦
    .bind (.mapM fun _ _ ↦ fixed_wotsPk h _ _ _) fun _ ↦ .bind (fixed_merkle h _ _ _ _)
      fun _ ↦ .pure _

theorem fixed_search (P : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ attempts c : ℕ, Fixed σ impl (search P e m R0 attempts c)
  | 0, _ => .pure _
  | attempts + 1, c => .bind (fixed_th h _ _ _) fun _ ↦
      .ite _ (fun _ ↦ .pure _) fun _ ↦ fixed_search P e m R0 attempts (c + 1)

theorem fixed_path (sk : SecretKey) (e : ℕ) : Fixed σ impl (path sk e) :=
  .bind (.mapM fun _ _ ↦ fixed_wotsPk h _ _ _) fun _ ↦ .bind (fixed_merkle h _ _ _ _)
    fun _ ↦ .pure _

theorem fixed_sign (sk : SecretKey) (e : ℕ) (m : Bytes) : Fixed σ impl (sign sk e m) := by
  refine .ite _ (fun _ ↦ .pure _) fun _ ↦ .bind (.map _ (fixed_th h _ _ _)) fun R0 ↦
    .bind (fixed_search h _ _ _ _ _ _) fun r ↦ ?_
  rcases r with _ | ⟨R, x⟩
  · exact .pure _
  · exact .bind (.mapM fun _ _ ↦ .bind (fixed_th h _ _ _) fun _ ↦ fixed_chain h _ _ _ _ _ _)
      fun _ ↦ .bind (fixed_path h _ _) fun _ ↦ .pure _

theorem fixed_verify (pk m sig : Bytes) : Fixed σ impl (verify pk m sig) :=
  .ite _ (fun _ ↦ .pure _) fun _ ↦ .bind (fixed_th h _ _ _) fun _ ↦
    .ite _ (fun _ ↦ .pure _) fun _ ↦
      .bind (.mapM fun _ _ ↦ fixed_chain h _ _ _ _ _ _) fun _ ↦
        .bind (fixed_th h _ _ _) fun _ ↦ .bind (fixed_climb h _ _ _ _) fun _ ↦ .pure _

end leanXmss.Spec
