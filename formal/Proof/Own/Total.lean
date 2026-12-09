module

public import Proof.Own.Budget
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# The adversary's world queries

`OnWorld pW` selects the world queries in `pW` of a computation that also asks a second oracle; the
adversary's own hash calls are its world hash queries (`isAdvHashAction_iff`).
-/

open OracleComp OracleSpec

namespace leanXmss.Security

/-- The world queries of a computation that also asks a second oracle. -/
def OnWorld {ιW ιS : Type} (pW : ιW → Prop) : ιW ⊕ ιS → Prop
  | .inl w => pW w
  | .inr _ => False

instance {ιW ιS : Type} (pW : ιW → Prop) [DecidablePred pW] : DecidablePred (OnWorld (ιS := ιS) pW) :=
  fun t => match t with
    | .inl w => inferInstanceAs (Decidable (pW w))
    | .inr _ => isFalse id

theorem not_onWorld_inr {ιW ιS : Type} (pW : ιW → Prop) (r : ιS) : ¬OnWorld pW (.inr r : ιW ⊕ ιS) := id

theorem isAdvHashAction_iff (t : (OracleWorld + SigningSpec).Domain) :
    IsAdvHashAction t ↔ OnWorld IsWorldHashQuery t := by
  rcases t with (_ | _) | _ <;> simp [IsAdvHashAction, OnWorld, IsWorldHashQuery]

end leanXmss.Security
end

end
