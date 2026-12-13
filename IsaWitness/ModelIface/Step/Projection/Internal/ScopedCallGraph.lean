/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ScopedCallGraph

open Lean Elab Command
open IsaWitness.Std.Kit.Closure

/-- Traverse the model's callees first, using checked lemmas as subtree boundaries. A caller may
    also inline
a primitive at its concrete arguments. Those heads are skipped only during enumeration. They still
    need a
kernel-checked proof wherever the caller invokes them. -/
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

/-- Check the next bounded slice of a frozen model action. New slices import the earlier slices so
    the
already checked callees become leaves. -/
elab "#scoped_call_slice " root:ident " using " holds:ident " as " proofNs:ident
    " reusing " "[" prior:ident,* "]" " inlining " "[" inline:ident,* "]"
    " take " count:num calleesOnly:(" callees_only")? " by " tactic:tacticSeq : command => do
  let namespaceNames := proofNs.getId :: prior.getElems.toList.map (·.getId)
  let inlineNames := inline.getElems.toList.map (·.getId)
  let graph := order (← getEnv) root.getId namespaceNames inlineNames
  let selectedGraph := if calleesOnly.isSome then graph.filter (· != root.getId) else graph
  let names ← selectedGraph.filterM isMonadicFn
  let selected := names.extract 0 count.getNat
  propGenNames m!"#scoped_call_slice {root.getId}: first {selected.size} of {names.size}"
    selected holds proofNs tactic

end IsaWitness.Std.UserView.ScopedCallGraph
