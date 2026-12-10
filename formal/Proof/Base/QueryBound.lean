module

public import Proof.Scheme.Game

section

@[expose] public section

/-!
# Counting hash queries

`countHashQueries` counts a computation's hash queries; simulated, it is the counted random oracle
(`simulateQ_countHashQueries`), and it leaves the result unchanged (`countHashQueries_forget`).
-/

namespace leanXMSS.Security

open OracleComp OracleSpec

noncomputable def countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    OracleComp OracleWorld (α × Nat) :=
  QueryCounting.counted (fun input : OracleWorld.Domain => input matches .inr _) computation

theorem simulateQ_countHashQueries {α : Type} (computation : OracleComp OracleWorld α) :
    simulateQ romImpl (countHashQueries computation) = (simulateQ countedRomImpl computation).run := by
  rw [countHashQueries, QueryCounting.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp [countedRomImpl, QueryImpl.withAddCost_apply]

theorem countHashQueries_forget {α : Type} (computation : OracleComp OracleWorld α) :
    Prod.fst <$> countHashQueries computation = computation :=
  QueryCounting.counted_forget _ computation

end leanXMSS.Security
end

end
