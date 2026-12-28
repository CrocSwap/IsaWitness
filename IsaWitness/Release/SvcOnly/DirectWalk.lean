/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import IsaWitness.Release.SvcOnly.DirectRules
public meta import IsaWitness.Release.SvcOnly.DirectRules
public import IsaWitness.Forms.Export.CallsWalk
public meta import IsaWitness.Forms.Export.CallsWalk

@[expose] public section
open Lean Meta Elab Tactic
open IsaWitness.Forms.Kit.Calls.Walk
namespace IsaWitness.Release.Export.SvcOnly.DirectKit

meta def directRule (n : Name) : Name :=
  n.replacePrefix `IsaWitness.Forms.Kit.Calls `IsaWitness.Release.Export.SvcOnly.DirectKit

meta def directStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOf ``IsaWitness.Release.Export.SvcOnly.directArg then
    if let some [] ← observing? (evalTacticAt (← `(tactic| exact True.intro)) g) then return []
    if let some [] ← observing? (evalTacticAt (← `(tactic|
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h)) g) then return []
    let arg ← whnfD t.appArg!
    let g ← g.replaceTargetDefEq (mkApp t.appFn! arg)
    if let some gs ← splitTarget? g then return ← pruneDead gs
    throwError "direct_walk: unresolved exception record{indentExpr arg}"
  unless t.isAppOf ``IsaWitness.Std.Prog.Direct do
    return ← IsaWitness.Forms.Kit.Calls.Walk.step g
  let args := t.getAppArgs
  let p ← expose args.back!.consumeMData.headBeta
  let g ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p))
  let fn := p.getAppFn
  if fn.isFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      unless (← whnfR d.type).isForall do continue
      if let some gs ← observing? (g.apply (mkFVar d.fvarId)) then
        if gs.isEmpty then return []
    throwError "direct_walk: no continuation hypothesis for{indentExpr p}"
  let some h := fn.constName? | throwError "direct_walk: program head is not a constant{indentExpr p}"
  if let some r := ctorRule h then return ← applyConst g (directRule r)
  match (ckExt.getState (← getEnv)).find? h with
  | some (some l) => return ← applyConst g (directRule l)
  | some none =>
    let some p' ← withTransparency .all (unfoldDefinition?
        p) | throwError "direct_walk: cannot unfold {h}"
    return [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'.headBeta))]
  | none =>
    if h == ``ite || h == ``dite || h == ``cond || (← isMatcher h) then
      if h == ``ite && p.getAppNumArgs >= 5 &&
          !p.getAppArgs[1]!.hasFVar && !p.getAppArgs[2]!.hasFVar then
        let a := p.getAppArgs
        let rest := a.extract 5 a.size
        let d ← whnf a[2]!
        if d.isAppOf ``Decidable.isTrue then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[3]! rest).headBeta))]
        if d.isAppOf ``Decidable.isFalse then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[4]! rest).headBeta))]
      if h == ``cond && p.getAppNumArgs >= 4 && !p.getAppArgs[1]!.hasFVar then
        let a := p.getAppArgs
        let rest := a.extract 4 a.size
        let b ← whnf a[1]!
        if b.isConstOf ``Bool.true then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[2]! rest).headBeta))]
        if b.isConstOf ``Bool.false then
          return [← g.replaceTargetDefEq
            (mkAppN t.getAppFn (args.pop.push (mkAppN a[3]! rest).headBeta))]
      if h == ``ite && p.getAppNumArgs == 5 then
        let gs ← (← applyConst g ``ite_elim).mapM fun gi => do pure (← gi.intro1).2
        return ← pruneDead gs
      if h == ``dite && p.getAppNumArgs == 5 then
        let gs ← (← applyConst g ``dite_elim).mapM fun gi => do pure (← gi.intro1).2
        return ← pruneDead gs
      if h == ``cond && p.getAppNumArgs == 4 then
        let gs ← (← applyConst g ``cond_elim).mapM fun gi => do pure (← gi.intro1).2
        return ← pruneDead gs
      let some gs ← splitTarget? g | throwError "walk: split failed at {h}"
      return ← pruneDead gs
    throwError "direct_walk: no ck_rule/ck_unfold row for head {h}{indentExpr p}"

meta partial def directWalk (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  for g' in ← directStep g do directWalk g'


elab "direct_walk" : tactic => do
  for g in ← getUnsolvedGoals do directWalk g
  setGoals []

end IsaWitness.Release.Export.SvcOnly.DirectKit
