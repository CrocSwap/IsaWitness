/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ScopedSystemTables
open Lean Elab Command
open IsaWitness.Std.Kit.Closure
set_option autoImplicit false
public section

private meta def isHandler (name : Name) : Bool :=
  if !(`ArmFull.Functions).isPrefixOf name then false else
    let key := (name.getString!.splitOn "_").getLast!
    key.length == 16 && key.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

meta def tableHandlers (env : Environment) (name : Name) : Array Name := Id.run do
  let some (.defnInfo defn) := env.find? name | return #[]
  let mut handlers := #[]
  for head in defn.value.getUsedConstants do
    if isHandler head then handlers := handlers.push head
  return handlers.qsort (fun a b => toString a < toString b)


private meta def proveHandler (name : Name) (holds : TSyntax `term) (destinationNs : Name)
    (tactic : TSyntax ``Lean.Parser.Tactic.tacticSeq) : CommandElabM Bool := do
  let destination := destinationNs ++ name
  if (← getEnv).contains destination then
    return true
  let head := mkCIdent name
  let lemma := mkIdent (`_root_ ++ destination)
  let errorsBefore := (← get).messages.toList.length
  let begin ← IO.monoMsNow
  IO.eprintln s!"[system-table] begin {name}"
  let statement ← `(command|
    set_option Elab.async false in
    set_option maxRecDepth 24000 in
    set_option maxHeartbeats 200000 in
    theorem $lemma:ident : prop_stmt% @$head:ident ($holds) := by
      intros
      unfold $head:ident
      ($tactic)
      done)
  withEnableInfoTree false (elabCommand statement)
  IO.eprintln s!"[system-table] {name}: {(← IO.monoMsNow) - begin}ms"
  let errors := (← get).messages.toList.drop errorsBefore
  if errors.any (·.severity == .error) || !(← getEnv).contains destination then
    return false
  liftCoreM do
    let used ← collectAxioms destination
    return used.all (fun item => [``propext, ``Classical.choice, ``Quot.sound].contains item)

/-- Kernel-check a bounded slice of the actual generated selector-table handlers.
Excluded names are explicit proof boundaries whose lemmas are supplied separately. -/
elab "#scoped_system_slice " table:ident " from " start:num " take " count:num
    " using " holds:term:max " as " proofNs:ident " excluding " "[" excluded:ident,* "]"
    " by " tactic:tacticSeq : command => do
  let names := tableHandlers (← getEnv) table.getId
  if names.isEmpty then
    throwError "No model handler constants found in {table.getId}"
  let endIndex := min (start.getNat + count.getNat) names.size
  let omitted := excluded.getElems.map (·.getId)
  let selected := (names.extract start.getNat endIndex).filter (fun n => !omitted.contains n)
  let mut failed := #[]
  for name in selected do
    unless ← proveHandler name holds proofNs.getId.eraseMacroScopes tactic do
      failed := failed.push name
  if failed.isEmpty then
    logInfo m!"{table.getId} [{start.getNat}:{endIndex}] of {names.size}: proved {selected.size}"
  else
    logError m!"{table.getId} [{start.getNat}:{endIndex}] failed: {failed.toList}"

end
end IsaWitness.Std.UserView.ScopedSystemTables
