/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: registered, kernel-checked leaf frames for the source projection prover.
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public meta import Lean

public section
meta section
open Lean Meta

namespace IsaWitness.Std.Kit.Tools.ProjectionFrameLeaves

register_option isawitness.sourceFrame.projectionFacts : String := {
  defValue := ""
  descr := "Comma-separated fully qualified leaf projection-frame theorems"
}

def checkedFacts (predicate : Name) : MetaM (Array (Name × Name)) := do
  let raw := isawitness.sourceFrame.projectionFacts.get (← getOptions)
  let mut facts := #[]
  for item in raw.splitOn "," do
    let item := item.trimAscii.toString
    if item.isEmpty then continue
    let pieces := item.splitOn "."
    if pieces.any String.isEmpty then
      throwError "projection frame fact: malformed fully qualified name"
    let name := pieces.foldl Name.str Name.anonymous
    let info ← getConstInfo name
    unless Lean.wasOriginallyTheorem (← getEnv) name do
      throwError "projection frame fact must be a theorem: {name}"
    let rec conclusion : Expr → Expr
      | .forallE _ _ body _ => conclusion body
      | body => body
    let frame := conclusion info.type
    unless frame.isAppOf predicate do
      throwError "projection frame fact must directly conclude {predicate}: {name}"
    let some root := frame.getAppArgs.back!.getAppFn.constName? |
      throwError "projection frame fact must describe a named action: {name}"
    facts := facts.push (root, name)
  return facts

def checkedFact? (target action : Expr) (facts : Array (Name × Name)) : MetaM (Option Expr) := do
  let root := action.getAppFn.constName?
  for (factRoot, name) in facts do
    if root != some factRoot then continue
    let saved ← saveState
    let result ← tryCatchRuntimeEx (do
      let proof ← mkFreshExprSyntheticOpaqueMVar target
      let goals ← proof.mvarId!.apply (← mkConstWithFreshMVarLevels name)
      for goal in goals do
        goal.withContext do
          let proposition ← instantiateMVars (← goal.getType)
          unless ← isProp proposition do
            throwError "projection frame fact leaves a data argument"
          let evidence ← mkDecideProof proposition
          goal.assign evidence
      let proof ← instantiateMVars proof
      if proof.hasMVar || proof.hasSorry then
        throwError "projection frame fact is incomplete"
      return some proof) (fun _ => pure none)
    if result.isSome then return result
    saved.restore
  return none

end IsaWitness.Std.Kit.Tools.ProjectionFrameLeaves
end
