module

public import Proof.Spec.CountBlocks

@[expose] public section

/-!
# The calls of key generation

Key generation makes `2 + 2^H · 306 + (2^H − 1) = 307 · 2^32 + 1` calls of `π`, whatever `π`
answers: `S` and the parameter, the `2^H` one-time public keys, and the `2^H − 1` nodes of the tree.
Its secret key has an `S` of 32 bytes and a parameter of `N`.
-/

namespace leanXmss.Spec

open Model Calls

/-- The calls of `π` of key generation. -/
def keygenCalls : ℕ := 2 + 2 ^ H * 306 + (2 ^ H - 1)

theorem keygenCalls_eq : keygenCalls = 1_318_554_959_873 := by decide

/-- The lengths that the signer's calls depend on. -/
structure SecretKey.WellFormed (sk : SecretKey) : Prop where
  S : sk.S.length = 32
  P : sk.P.length = N

namespace Calls

theorem merkleCalls_H : merkleCalls (2 ^ H) H = 2 ^ H - 1 := by decide +kernel

/-- Key generation from a 32-byte seed: `keygenCalls` calls, a well-formed secret key. -/
theorem runs_keygen (seed : Bytes) (hseed : seed.length = 32) :
    Runs (keygen seed) fun out n ↦ out.2.WellFormed ∧ n = keygenCalls := by
  unfold keygen schemeSeed parameter
  refine (runs_keccak256 _).bind fun S n hS ↦
    (runs_th_input _ (by rw [List.length_replicate]; exact N_le_PAD) (adrs_length _ _ _ _)).bind
      fun P n' hP ↦ ?_
  have hP' : P.length ≤ PAD := hP.1 ▸ N_le_PAD
  refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 306) _ fun e _ ↦
    runs_wotsPk e hP' hS.1).bind fun leaves m hl ↦
      (runs_merkle 0 hP' H leaves fun v hv ↦ (Forall₂.mem hl.1 v hv).le).bind fun levels k hk ↦
        Runs.pure _ ⟨⟨hS.1, hP.1⟩, ?_⟩
  rw [hS.2, hP.2, hl.2, hk.2.2, ← hl.1.length_eq, List.length_range, merkleCalls_H, sum_map_const,
    List.length_range, List.length_append, List.length_append, List.length_append, TAG_length,
    hseed, hS.1, le_length, le_length]
  unfold keygenCalls
  generalize 2 ^ H = M
  omega

end Calls

end leanXmss.Spec
