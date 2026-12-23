module

public meta import Lean.Elab.Command

public section

namespace HashSigTools

open Lean Elab Command Meta

/-- `kernel_rfl_theorem name : ∀ xs, lhs = rhs` adds the theorem with proof `fun xs ↦ rfl`, checked
by the kernel alone. The elaborator's definitional unfolding substitutes each `let` of a long
generated schedule into the whole remaining body, which makes `rfl` impractical there; the kernel
checks the same equation in seconds. The result depends on no axiom beyond those of `lhs` and `rhs`. -/
syntax (name := kernelRflTheorem) "kernel_rfl_theorem " ident " : " term : command

@[command_elab kernelRflTheorem] meta def elabKernelRflTheorem : CommandElab
  | `(kernel_rfl_theorem $id:ident : $t:term) => liftTermElabM do
    let type ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    if type.hasMVar then throwError "kernel_rfl_theorem: the statement has metavariables"
    let value ← forallTelescope type fun xs body => do
      let some (_, lhs, _) := body.eq? | throwError "kernel_rfl_theorem: not an equation"
      mkLambdaFVars xs (← mkEqRefl lhs)
    addDecl <| .thmDecl
      { name := (← getCurrNamespace) ++ id.getId, levelParams := [], type, value }
  | _ => throwUnsupportedSyntax

end HashSigTools
