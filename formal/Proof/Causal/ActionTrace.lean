module

public import Proof.Scheme.Basic
public import Proof.Replay.VerifyChains
public import Proof.Base.QueryBound
public import Proof.FirstLane.Coupling
public import Proof.Chains.TableList
public import Proof.Classification.ForgeryCases
public import VCVio.OracleComp.QueryTracking.SubSpec
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# The attacker's action trace

An `AttackerAction` is an adversary hash query or a signing request with its answer, and an
`AttackerActionTrace` lists them in order. It projects to its hash inputs
(`AttackerActionTrace.hashInputs`) and to the signing log (`AttackerActionTrace.toSigningLog`);
`attackerActionFragment` records one oracle query (a uniform query records nothing), with
`signingLogFragment` as its signing part (`attackerActionFragment_toSigningLog`).
-/

namespace leanXmss.Security

inductive AttackerAction where
  | hash (input : HashInput)
  | sign (request : SignRequest) (signature : Option Signature)

abbrev AttackerActionTrace := List AttackerAction

end leanXmss.Security

open OracleComp OracleSpec

namespace leanXmss.Security.CappedChain

abbrev AttackerAction := leanXmss.Security.AttackerAction

abbrev AttackerActionTrace := leanXmss.Security.AttackerActionTrace

def AttackerAction.hashInput? : AttackerAction → Option HashInput
  | .hash input => some input
  | .sign _request _signature => none

def AttackerAction.signingEntry? :
    AttackerAction → Option ((_request : SignRequest) × Option Signature)
  | .hash _ => none
  | .sign request signature => some ⟨request, signature⟩

def AttackerActionTrace.hashInputs (trace : AttackerActionTrace) : List HashInput :=
  trace.filterMap AttackerAction.hashInput?

@[simp]
theorem AttackerActionTrace.hashInputs_append
    (left right : AttackerActionTrace) :
    (left ++ right).hashInputs = left.hashInputs ++ right.hashInputs := by
  simp [AttackerActionTrace.hashInputs]

def AttackerActionTrace.toSigningLog
    (trace : AttackerActionTrace) : QueryLog SigningSpec :=
  trace.filterMap AttackerAction.signingEntry?

@[simp]
theorem AttackerActionTrace.toSigningLog_append
    (left right : AttackerActionTrace) :
    (left ++ right).toSigningLog = left.toSigningLog ++ right.toSigningLog := by
  simp [AttackerActionTrace.toSigningLog]

def attackerActionFragment
    (input : (OracleWorld + SigningSpec).Domain)
    (output : (OracleWorld + SigningSpec).Range input) : AttackerActionTrace :=
  match input with
  | .inl (.inl _) => []
  | .inl (.inr hashInput) => [.hash hashInput]
  | .inr request => [.sign request output]

@[simp]
theorem attackerActionFragment_toSigningLog
    (input : (OracleWorld + SigningSpec).Domain)
    (output : (OracleWorld + SigningSpec).Range input) :
    (attackerActionFragment input output).toSigningLog = signingLogFragment input output := by
  cases input with
  | inl worldInput => cases worldInput <;> rfl
  | inr request => rfl

end leanXmss.Security.CappedChain
end

end
