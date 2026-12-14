/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ScopedCallLayer

open Lean Elab Command
open IsaWitness.Std.Kit.Closure

private meta def order (env : Environment) (root : Name) (proofNamespaces : List Name)
    (inlineHeads : List Name) : Array Name := Id.run do
  let mut ordered : Array Name := #[]
  let mut visited : NameSet := {}
  let mut work : Array (Name × Bool) := #[(root, false)]
  while h : work.size > 0 do
    let (name, done) := work.back
    work := work.pop
    if done then
      ordered := ordered.push name
      continue
    if visited.contains name then continue
    visited := visited.insert name
    if inlineHeads.contains name || proofNamespaces.any (fun ns => env.contains (ns ++ name)) then
      continue
    work := work.push (name, true)
    if let some (.defnInfo definition) := env.find? name then
      for child in definition.value.getUsedConstants do
        if (`ArmFull.Functions).isPrefixOf child && !visited.contains child then
          work := work.push (child, false)
  return ordered

/-- Return the ready frontier: every unproved monadic function reachable from `root` whose
    unproved monadic callees (even through non-monadic helpers) are all already proved. -/
private meta def readyFrontier (env : Environment) (root : Name) (proofNamespaces : List Name)
    (inlineHeads : List Name) (exclude : List Name) (calleesOnly : Bool) :
    CommandElabM (Array Name) := do
  let graph := order env root proofNamespaces inlineHeads
  let mut hasUnproved : NameSet := {}
  let mut ready : Array Name := #[]
  for name in graph do
    let mut childHas := false
    if let some (.defnInfo defn) := env.find? name then
      for child in defn.value.getUsedConstants do
        if child != name && hasUnproved.contains child then
          childHas := true
          break
    let isMon ← isMonadicFn name
    if isMon && !childHas && !(calleesOnly && name == root) && !exclude.contains name then
      ready := ready.push name
    if isMon || childHas then
      hasUnproved := hasUnproved.insert name
  return ready

/-- Check one parallel shard (`shard k of n`) of the ready frontier of a frozen model action.
    Shards within the same layer have no dependencies on each other and build in parallel. -/
elab "#scoped_call_layer " root:ident " using " holds:ident " as " proofNs:ident
    " reusing " "[" prior:ident,* "]" " inlining " "[" inline:ident,* "]"
    " excluding " "[" excl:ident,* "]"
    " shard " idx:num " of " total:num calleesOnly:(" callees_only")?
    " by " tactic:tacticSeq : command => do
  let namespaceNames := proofNs.getId :: prior.getElems.toList.map (·.getId)
  let inlineNames := inline.getElems.toList.map (·.getId)
  let exclNames := excl.getElems.toList.map (·.getId)
  let ready ← readyFrontier (← getEnv) root.getId namespaceNames inlineNames exclNames
    calleesOnly.isSome
  let k := idx.getNat
  let n := max 1 total.getNat
  let mut selected : Array Name := #[]
  for i in [0:ready.size] do
    if i % n == k then
      selected := selected.push ready[i]!
  propGenNames m!"#scoped_call_layer {root.getId} ({k}/{n}): {selected.size} of {ready.size}"
    selected holds proofNs tactic

end IsaWitness.Std.UserView.ScopedCallLayer
