module

public import Proof.Classification.Loss

section

@[expose] public section

/-!
# The second lane

`WinningSecondLaneBadEventOccurs` is a cached selection or a structural collision in the capped game
with the encoding trace. `Proof/Classification/Lanes.lean` splits a win into it and the exact first
lane, and `Proof/Own/SecondLane.lean` bounds its probability (`secondLane_add_extra_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXmss.Security

def WinningSecondLaneBadEventOccurs
    (execution : CappedEncodingTraceExecution) : Prop :=
  WinningCachedSelectionOccurs execution ∨
    WinningStructuralCollisionOccurs execution.2.1.1 execution.1

end leanXmss.Security
end

end
