/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Eval
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof IsaWitness.Std.ArchFacts

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts.S3Straddle
set_option autoImplicit false

def SameE0pd (a b : S1TTWParams) : Prop := b.e0pd = a.e0pd

private meta def hasVaRangeCond (e : Lean.Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf ``VARange.VARange_LOWER).isSome

meta def e0pdStepCore : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``OkR 4 do throwError "e0pd_step: not OkR"
  let m := ty.getAppArgs[1]!.consumeMData
  let run (t : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM Unit :=
    Lean.Elab.Tactic.evalTactic t
  if m.isLet || m.isMData || m.isHeadBetaTarget then run (← `(tactic| okr_norm)); return
  match m.getAppFn.constName? with
  | some ``Pure.pure => run (← `(tactic| refine OkR.pure ?_))
  | some ``ite =>
    let saved ← Lean.Elab.Tactic.saveState
    try
      run (← `(tactic| refine OkR.ite (fun h => absurd h (by decide)) (fun _ => ?_)))
      return
    catch _ => saved.restore (restoreInfo := false)
    run (← `(tactic| refine OkR.ite (fun _ => ?_) (fun _ => ?_)))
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
      if xty.isConstOf ``S1TTWParams && (x.isAppOf ``ite || x.isAppOf ``Bind.bind) then
        if hasVaRangeCond x then
          let targetP := ty.getAppArgs[3]!
          let pS ← Lean.Elab.Term.exprToSyntax targetP
          run (← `(tactic| refine OkR.bind (Q := $pS) ?_ (fun _ _ => ?_)))
          return
        let base? ← match ← blockBase? x with
          | some b => pure (some b)
          | none => lastWalkParams
        if let some w := base? then
          let wS ← Lean.Elab.Term.exprToSyntax w
          run (← `(tactic| refine OkR.bind (Q := SameE0pd $wS) ?_ (fun _ _ => ?_)))
          return
      let saved ← Lean.Elab.Tactic.saveState
      try
        let ev ← `(tactic| first | assumption | eval_tac)
        run (← `(tactic| (refine OkR.bind (OkR.ofEvalTo (by $ev:tactic)) (fun _ h => ?_); subst h)))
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
        run (← `(tactic| refine OkR.bind (OkR.ofDetH (R := fun _ _ => True) (by det_tac))
                    (fun _ _ => ?_)))
        return
      catch e =>
        saved.restore (restoreInfo := false)
        match x.getAppFn.constName? with
        | some n =>
          if isModelFn x then run (← `(tactic| unfold $(Lean.mkIdent n):ident))
          else throw e
        | none => throw e
  | _ =>
    try run (← `(tactic| okr_norm))
    catch _ => throwError "e0pd_step: unexpected program head {m.getAppFn}"

macro "e0pd_leaf" : tactic => `(tactic| (
  repeat' (first | rfl | ((try simp only [SameE0pd] at *); simp only [*]; done) | split)))

meta def e0pdTacCore : Lean.Elab.Tactic.TacticM Unit := do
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
      let isOkR ← g.withContext do
        pure ((← Lean.instantiateMVars (← g.getType)).isAppOf ``OkR)
      let leaf ← if isOkR then pure false else try
          let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover <|
            Lean.Elab.Tactic.evalTactic (← `(tactic| e0pd_leaf)))
          pure gs.isEmpty
        catch _ => pure false
      if leaf then todo := rest
      else
        saved.restore (restoreInfo := false)
        let step ← try
            pure (some (← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover e0pdStepCore)))
          catch _ => pure none
        match step with
        | some gs => todo := gs ++ rest
        | none => left := left ++ [g]; todo := rest
  Lean.Elab.Tactic.setGoals (left ++ todo)

elab "e0pd_tac" : tactic => e0pdTacCore

end IsaWitness.Std.ArchFacts.S3Straddle
