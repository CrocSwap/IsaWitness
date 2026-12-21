/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Defs.ModelFn
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Ok0
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Ok1
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Ok2
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Ok3
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Ok4
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Ok5
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Ok6
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

/-!
# The two VA halves share the stage 1 walk controls

`AArch64_S1TTWParamsEL10` / `…EL20` compute `ee`, `ha`, `hd` from `SCTLR_ELx`, `TCR_ELx` (and
`HCR_EL2.E2H`) and
FEAT_HAFDBS only, in either VA half; the configurations `cfgAt` selects for two VAs of one state
therefore agree on
them, and on the regime, which does not depend on the VA.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-- Head-normalize the program of an `OkR` goal. -/
elab "okr_norm" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let x ← Lean.Meta.whnfCore args[1]!.consumeMData
    if x == args[1]! then throwError "okr_norm: no progress at {x.getAppFn}"
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq (Lean.mkAppN ty.getAppFn (args.set! 1
        x))]

/-- The latest local of walk-parameter type. -/
meta def lastWalkParams : Lean.MetaM (Option Lean.Expr) := do
  let mut r := none
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail then continue
    if (← Lean.instantiateMVars d.type).isConstOf ``S1TTWParams then r := some d.toExpr
  return r

/-- The walk parameters a branch block starts from: the value of its first `pure` branch reached
through `else`
branches (the code generator's `if c then do … else pure walkparams`). -/
meta partial def blockBase? (x : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let x ← Lean.Meta.whnfCore x.consumeMData
  if x.isAppOfArity ``ite 5 then
    match ← blockBase? x.getAppArgs[4]! with
    | some b => return some b
    | none => blockBase? x.getAppArgs[3]!
  else if x.isAppOfArity ``Pure.pure 4 then
    let v := x.getAppArgs[3]!
    if v.hasLooseBVars then return none
    return some v
  else return none

meta def okrStepCore : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``OkR 4 do throwError "okr_step: not OkR"
  let m := ty.getAppArgs[1]!.consumeMData
  let run (t : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.evalTactic
      t
  if m.isLet || m.isMData || m.isHeadBetaTarget then run (← `(tactic| okr_norm)); return
  match m.getAppFn.constName? with
  | some ``Pure.pure => run (← `(tactic| refine OkR.pure ?_))
  | some ``ite => run (← `(tactic| refine OkR.ite (fun _ => ?_) (fun _ => ?_)))
  | some ``Bind.bind =>
    let x ← Lean.Meta.whnfCore (m.getAppArgs[4]!.consumeMData)
    let xty := m.getAppArgs[2]!
    match x.getAppFn.constName? with
    | some ``Bind.bind => run (← `(tactic| refine OkR.bindAssoc ?_))
    | some ``Pure.pure => run (← `(tactic| refine OkR.pureBind ?_))
    | _ =>
      if headLast x == "readReg" then
        run (← `(tactic| (refine OkR.bind (OkR.readReg _) (fun _ h => ?_); subst h)))
        return
      -- a walk-parameter block: it keeps the controls of the latest walk parameters
      if xty.isConstOf ``S1TTWParams && (x.isAppOf ``ite || x.isAppOf ``Bind.bind) then
        let base? ← match ← blockBase? x with
          | some b => pure (some b)
          | none => lastWalkParams
        if let some w := base? then
          let wS ← Lean.Elab.Term.exprToSyntax w
          run (← `(tactic| refine OkR.bind (Q := SameCtl $wS) ?_ (fun _ _ => ?_)))
          return
      -- a value from an `EvalTo` hypothesis, or by evaluating a register-only block
      let saved ← Lean.Elab.Tactic.saveState
      try
        run (← `(tactic| (refine OkR.bind (OkR.ofEvalTo (by first | assumption | eval_tac)) (fun _
                            h => ?_); subst h)))
        return
      catch _ => saved.restore (restoreInfo := false)
      let saved ← Lean.Elab.Tactic.saveState
      try
        run (← `(tactic| first
          | refine OkR.bind (haveS1TG_ok _ _) (fun _ _ => ?_)
          | refine OkR.bind (el2Enabled_ok _) (fun _ _ => ?_)
          | refine OkR.bind (iteFalse_ok (sctlr2El2_ok _)) (fun _ _ => ?_)
          | refine OkR.bind (iteFalse_ok (tcr2El1_ok _)) (fun _ _ => ?_)
          | refine OkR.bind (iteFalse_ok (tcr2El2_ok _)) (fun _ _ => ?_)
          | refine OkR.bind (undefS1TTW_ok _ _) (fun _ _ => ?_)))
        return
      catch _ => saved.restore (restoreInfo := false)
      let saved ← Lean.Elab.Tactic.saveState
      try
        run (← `(tactic| refine OkR.bind (OkR.ofDetH (R := fun _ _ => True) (by det_tac)) (fun _
            _ => ?_)))
        return
      catch e =>
        saved.restore (restoreInfo := false)
        -- inline a model call `det_tac` cannot frame whole
        match x.getAppFn.constName? with
        | some n =>
          if isModelFn x then run (← `(tactic| unfold $(Lean.mkIdent n):ident))
          else throw e
        | none => throw e
  | _ =>
    try run (← `(tactic| okr_norm))
    catch _ => throwError "okr_step: unexpected program head {m.getAppFn}"

elab "okr_step" : tactic => okrStepCore

/-- Close a `SameCtl` leaf: the controls are unchanged in every branch of the record. -/
macro "okr_leaf" : tactic => `(tactic| (refine ⟨?_, ?_, ?_⟩ <;>
  repeat' (first | rfl | ((try simp only [SameCtl] at *); simp only [*]; done) | split)))

/-- Step to the leaves, closing each `SameCtl` leaf: an iterative worklist (a `repeat` nests as deep
as the bind
chain). Goals no rule closes are left. -/
meta def okrTacCore : Lean.Elab.Tactic.TacticM Unit := do
  let mut todo ← Lean.Elab.Tactic.getGoals
  let mut left : List Lean.MVarId := []
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then todo := rest; continue
      let saved ← Lean.Elab.Tactic.saveState
      let leaf ← try
          let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover <|
            Lean.Elab.Tactic.evalTactic (← `(tactic| okr_leaf)))
          pure gs.isEmpty
        catch _ => pure false
      if leaf then todo := rest
      else
        saved.restore (restoreInfo := false)
        let step ← try
            pure (some (← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover okrStepCore)))
          catch _ => pure none
        match step with
        | some gs => todo := gs ++ rest
        | none => left := left ++ [g]; todo := rest
  Lean.Elab.Tactic.setGoals (left ++ todo)

elab "okr_tac" : tactic => okrTacCore



end IsaWitness.Std.ArchFacts
