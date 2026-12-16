import Lean

/-!
# Which functions a compiled definition reaches

`check` follows the IR that Lean's compiler produced for a definition, through every
function it calls, and asserts which functions the closure contains and which it avoids.
It confirms that a `@[csimp]` substitution took effect, and that code compiled without it
still calls the readable functions. It reads the IR Lean stores in the environment, after
compiler simplification and before C generation.
-/

namespace HashSigTools.Runner.CompiledCalls

open Lean

/-- The functions reachable from `root` through the compiled IR, including `root`. -/
def reachable (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    unless seen.contains f do
      seen := seen.insert f
      if let some decl := IR.findEnvDecl env f then
        for g in IR.collectUsedDecls env [decl] do
          unless seen.contains g do
            todo := todo.push g
  return seen

/-- Fail unless the compiled closure of `root` contains every name in `reaches` and none in
`avoids`. -/
def check (root : Name) (reaches avoids : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  unless (IR.findEnvDecl env root).isSome do
    throwError "{root} has no compiled code"
  let calls := reachable env root
  for f in reaches do
    unless calls.contains f do
      throwError "the compiled code of {root} does not reach {f}"
  for f in avoids do
    if calls.contains f then
      throwError "the compiled code of {root} reaches {f}"

end HashSigTools.Runner.CompiledCalls
