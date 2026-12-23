module

public import Proof.Correctness.Transfer
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

@[expose] public section

open OracleComp OracleSpec

namespace leanXMSS.Spec.ForwardQueries

open Model

abbrev Fwd := KeccakState →ₒ KeccakState
abbrev FwdComp := OracleComp Fwd

def IsForward : RandomPermutationOracles.Domain → Prop
  | .inr (.forward _) => True
  | _ => False

private def queryForward (x : KeccakState) : FwdComp KeccakState := liftM (Fwd.query x)

private def toModel : QueryImpl Fwd Perm := fun x ↦ queryPermutation x

private def keccak (data : Bytes) : FwdComp Bytes :=
  Keccak.digestBytes <$> Keccak.keccak256With queryForward data

private def shake (data : Bytes) (read : HashSig.XofRead) : FwdComp Bytes :=
  Vector.toList <$> Keccak.shake256With queryForward data read.bytes

private theorem modelQuery :
    (fun x ↦ (Gen.simulateMap toModel).app (queryForward x)) = queryPermutation := by
  funext x
  simp [Gen.simulateMap, queryForward, toModel]

private theorem modelKeccak :
    (fun data ↦ (Gen.simulateMap toModel).app (keccak data)) = keccak256 := by
  funext data
  unfold keccak keccak256
  rw [Gen.MonadMap.app_map, Correctness.MonadMap.keccak256With, modelQuery]

private theorem modelShake :
    (fun data read ↦ (Gen.simulateMap toModel).app (shake data read)) = oracleShake := by
  funext data read
  unfold shake oracleShake shake256
  rw [Gen.MonadMap.app_map, Correctness.MonadMap.shake256With, modelQuery]

private theorem onlyForward {α : Type} (x : Perm α) (y : FwdComp α)
    (h : (Gen.simulateMap toModel).app y = x) : AllQueriesSatisfy x IsForward := by
  change simulateQ toModel y = x at h
  rw [← h]
  apply (allQueriesSatisfy_of_forall (fun _ => trivial) y).simulateQ
  intro t _
  exact (allQueriesSatisfy_query_iff _ _).mpr trivial

theorem keygen (seed : Bytes) (b : Nat) : AllQueriesSatisfy (Spec.keygen seed b) IsForward := by
  refine onlyForward _ (Gen.keygen keccak shake seed b) ?_
  rw [Gen.MonadMap.keygen, modelKeccak, modelShake, Gen.keygen_eq]
  rfl

theorem sign (key : SecretKey) (e : Nat) (m : Bytes) :
    AllQueriesSatisfy (Spec.sign key e m) IsForward := by
  refine onlyForward _ (Gen.sign keccak shake key e m) ?_
  rw [Gen.MonadMap.sign, modelKeccak, modelShake, Gen.sign_gen_eq]
  rfl

theorem verify (pk m sig : Bytes) :
    AllQueriesSatisfy (Spec.verify pk m sig) IsForward := by
  refine onlyForward _ (Gen.verify keccak pk m sig) ?_
  rw [Gen.MonadMap.verify, modelKeccak, Gen.verify_eq]

end leanXMSS.Spec.ForwardQueries
