import Lean

namespace HashSigTools.Runner.ImportPolicy

open Lean

private def afterLambdas : Expr → Nat → Option Expr
  | body, 0 => some body
  | .lam _ _ body _, count + 1 => afterLambdas body count
  | _, _ + 1 => none

/-- Lean generates an object-tag implementation of the constructor index. Check both bodies,
including the constructor order, before accepting this toolchain-generated override. -/
private def generatedCtorIdx (env : Environment) (decl impl : Name) : Bool := Id.run do
  let some ind := isCtorIdxCore? env decl | return false
  let some modIdx := env.getModuleIdxFor? ind.name | return false
  unless (`Scheme.Core).isPrefixOf env.header.moduleNames[modIdx.toNat]! do return false
  unless env.getModuleIdxFor? decl == some modIdx && env.getModuleIdxFor? impl == some modIdx do return false
  unless impl == .str decl "_impl" && ind.numCtors > 1 do return false
  let some (.defnInfo kernel) := env.find? decl | return false
  let some (.defnInfo compiled) := env.find? impl | return false
  unless kernel.type == compiled.type && kernel.levelParams == compiled.levelParams do return false
  unless Compiler.getInlineAttribute? env impl == some .alwaysInline && isProtected env impl &&
      isProtected env decl do return false
  let parameters := (List.range (ind.numParams + ind.numIndices)).map fun i ↦
    Expr.bvar (ind.numParams + ind.numIndices - i)
  let indType := mkAppN (.const ind.name (ind.levelParams.map Level.param)) parameters.toArray
  let n := ind.numParams + ind.numIndices + 1
  let some kernelBody := afterLambdas kernel.value n | return false
  let some compiledBody := afterLambdas compiled.value n | return false
  unless compiledBody.isAppOfArity ``getObjTagNat 2 && compiledBody.appArg! == .bvar 0 do return false
  unless compiledBody.getAppArgs[0]! == indType do return false
  unless kernelBody.isAppOfArity (.str ind.name "casesOn") (n + 1 + ind.numCtors) do return false
  let args := kernelBody.getAppArgs
  let some motive := afterLambdas args[ind.numParams]! (ind.numIndices + 1) | return false
  unless motive.isConstOf ``Nat && args[n]! == .bvar 0 do return false
  let paramsAndIndices := args.extract 0 ind.numParams ++ args.extract (ind.numParams + 1) n
  for (arg, i) in paramsAndIndices.toList.zipIdx do
    unless arg == .bvar (n - 1 - i) do return false
  for (ctor, index) in ind.ctors.zipIdx do
    let some (.ctorInfo info) := env.find? ctor | return false
    unless afterLambdas args[n + 1 + index]! info.numFields == some (.lit (.natVal index)) do return false
  return true

private def checker := `HashSigTools.Runner.ImportPolicy

def check (runner : Name) (reference : Bool) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let toolchain : List Name := [`Init, `Lean, `Std]
  let core : List Name := [`Scheme.Core, `HashSigTools.Reference]
  let common := core ++ [`Runner.Protocol, `HashSigTools.Runner.Protocol, runner]
  let allowed := toolchain ++ common ++ (if reference then [] else [`Fast, `HashSigTools.Fast])
  for h : i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]
    unless name == checker || allowed.any (·.isPrefixOf name) do
      throwError "{runner} imports {name}"
    let data := env.header.moduleData[i]!
    unless name == checker do
      for dependency in data.imports do
        if dependency.module == checker then
          throwError "runtime module {name} imports the runner import checker"
        if core.any (·.isPrefixOf name) && !(`Init :: core).any (·.isPrefixOf dependency.module) then
          throwError "reference core module {name} imports {dependency.module}"
    unless toolchain.any (·.isPrefixOf name) do
      for decl in data.constNames do
        if isExtern env decl then
          throwError "{runner} imports extern declaration {decl} from {name}"
        if let some impl := Compiler.getImplementedBy? env decl then
          unless generatedCtorIdx env decl impl do
            throwError "{runner} imports implementation override {decl} from {name}"
        if reference && Compiler.hasCSimpAttribute env decl then
          throwError "{runner} imports compiler substitution {decl} from {name}"

end HashSigTools.Runner.ImportPolicy
