/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.LiftableCheck
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# `effects_auto`: the program facts of `FormEffects`, by the structure of the program

Goals `p.Writes ws`, `p.Calls cs`, `p.ChoiceSites chs`, `p.NoRaise` for a concrete effect program
    `p` (with free
encoding fields). `prog_head` puts the program in head normal form with the structural stepper of
`LiftableCheck`
(delta + matcher/ite reduction, no evaluation of guards); then the constructor of `Prog` applies,
    and footprint
membership goals close by splitting on the field-dependent `ite`s.
-/

open Lean Meta Elab Tactic
open IsaWitness.Std
namespace IsaWitness.Std.UserView.EffectsAuto

/-- Put the program argument of a `Prog.{Writes,Calls,ChoiceSites,NoRaise}` goal in head normal
    form. -/
elab "prog_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t ← whnfR t
  let fn := t.getAppFn
  unless fn.isConstOf ``Prog.Writes || fn.isConstOf ``Prog.Calls || fn.isConstOf ``Prog.ChoiceSites
      ||
      fn.isConstOf ``Prog.NoRaise do throwError "prog_head: not a program-fact goal"
  let args := t.getAppArgs
  let p := args.back!
  let p' ← LiftableCheck.step p
  if p' == p then throwError "prog_head: already in head form"
  let t' := mkAppN fn (args.pop.push p')
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- `constructor`, only on a program-fact goal. -/
elab "prog_ctor" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let fn := t.getAppFn
  unless fn.isConstOf ``Prog.Writes || fn.isConstOf ``Prog.Calls || fn.isConstOf ``Prog.ChoiceSites
      ||
      fn.isConstOf ``Prog.NoRaise do throwError "prog_ctor: not a program-fact goal"
  evalTactic (← `(tactic| constructor))

/-- Is `n` a definition whose value is a footprint (`Footprint` / `List Loc`)? -/
meta def isFootprintDef (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  unless ci matches .defnInfo _ do return false
  forallTelescopeReducing ci.type fun _ b => do
    let b ← whnfR b
    return b.isConstOf ``Footprint || (b.isAppOf ``List && b.appArg!.isConstOf ``Loc)

/-- In hypothesis `h`, unfold every footprint-valued definition it mentions (appends, `ite`s and
    list literals stay
for `simp` and `split`). Fails when there is none. -/
elab "fp_head " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t ← instantiateMVars d.type
  let hs ← t.getUsedConstants.filterM (fun n => (isFootprintDef n : MetaM Bool))
  if hs.isEmpty then throwError "fp_head: nothing to unfold"
  for n in hs do
    evalTactic (← `(tactic| unfold $(mkIdent n):ident at $h:ident))

/-- Unfold every footprint-valued definition in the goal. -/
elab "ws_head" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let hs ← t.getUsedConstants.filterM (fun n => (isFootprintDef n : MetaM Bool))
  if hs.isEmpty then throwError "ws_head: nothing to unfold"
  for n in hs do
    evalTactic (← `(tactic| unfold $(mkIdent n):ident))

/-- Close `∀ l ∈ fp, l ∈ ws`: unfold the footprint, split its field-dependent `ite`s, unfold `ws`,
    decide. -/
elab "fp_close" : tactic => withMainContext do
  let hl := mkIdent `hl
  let l := mkIdent `l
  evalTactic (← `(tactic| (
    intro $l:ident $hl:ident
    repeat' (first
        | fp_head $hl:ident
        | (simp only [List.mem_append] at $hl:ident)
        | split at $hl:ident)
    all_goals (try simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
                              or_false] at $hl:ident)
    all_goals (repeat' (obtain $hl:ident | $hl:ident := $hl:ident))
    all_goals (try subst $hl:ident)
    all_goals (repeat' ws_head)
    all_goals simp (config := {decide := true}) [List.mem_append, List.mem_map, List.mem_finRange,
      List.mem_cons]
    done)))

/-- Close `(c).kind ∈ cs` when `c` is behind (possibly private) definitions: normalize `c`
    structurally, then
compute the kind. -/
elab "kind_close" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let args := t.getAppArgs
  unless t.isAppOf ``Membership.mem && args.size == 5 do throwError "kind_close: not a membership"
  let k := args[4]!
  unless k.isAppOf ``Call.kind do throwError "kind_close: not a call kind"
  let kargs := k.getAppArgs
  let c' ← LiftableCheck.step kargs.back!
  let k' := mkAppN k.getAppFn (kargs.pop.push c')
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN t.getAppFn (args.set! 4 k'))]
  evalTactic (← `(tactic| (simp only [Call.kind, Mem.Call.kind, Exc.kind, List.mem_cons,
                                      List.mem_singleton,
    or_true, true_or, reduceCtorEq]; done)))

theorem gpr_mem_userLocs (i : Fin 31) : Loc.gpr i ∈ userLocs :=
  by simp [userLocs, List.mem_finRange]
theorem z_mem_userLocs (i : Fin 32) : Loc.z i ∈ userLocs := by simp [userLocs, List.mem_finRange]

macro "effect_step" : tactic =>
  `(tactic| (first
    | exact Prog.Writes.done | exact Prog.Calls.done | exact Prog.ChoiceSites.done | exact
          Prog.NoRaise.done
    | decide
    | (simp only [Call.kind, Mem.Call.kind, Exc.kind, List.mem_cons, List.mem_singleton,
                  List.mem_append, or_true,
        true_or, reduceCtorEq]; done)
    | fp_close
    | kind_close
    | prog_ctor
    | (intro _)
    | prog_head
    | split))

macro "effects_auto" : tactic => `(tactic| repeat' effect_step)

/-- In `h : c ∈ L`, expand `L` (a specification's case list, possibly behind private builders) to a
    list literal. -/
elab "cases_head " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t ← instantiateMVars d.type
  let args := t.getAppArgs
  unless t.isAppOf ``Membership.mem && args.size == 5 do throwError "cases_head: not a membership"
  let elems ← LiftableCheck.listElems args[3]!
  let ty := args[0]!
  let lit ← mkListLit ty elems.toList
  let t' := mkAppN t.getAppFn (args.set! 3 lit)
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq d.fvarId t']

/-- A `FormEffects` field over every case: enumerate the cases, then `effects_auto` on each case
    program. -/
elab "effects_cases" : tactic => withMainContext do
  let c := mkIdent `c
  let hc := mkIdent `hc
  evalTactic (← `(tactic| (
    intro $c:ident $hc:ident _ _ _
    cases_head $hc:ident
    repeat' (rcases $hc:ident with _ | ⟨_, $hc:ident⟩)
    all_goals effects_auto)))

end IsaWitness.Std.UserView.EffectsAuto
