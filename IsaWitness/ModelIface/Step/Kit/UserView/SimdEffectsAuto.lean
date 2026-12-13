/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.UserView.EffectsAuto
public import IsaWitness.ModelIface.Step.Kit.SimdEffectFacts
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Effect inference for SIMD programs that pass their continuation through several control
    wrappers. -/
open Lean Meta Elab Tactic
open IsaWitness.Std

namespace IsaWitness.Std.UserView.SimdEffectsAuto

private meta def wrapperSuffix : Name → Option String
  | ``SimdAccess.askEL2 => some "askEL2"
  | ``SimdAccess.askHost => some "askHost"
  | ``SimdAccess.askFullA64 => some "askFullA64"
  | ``SimdAccess.fpTrap => some "fpTrap"
  | ``SimdAccess.checkEL3 => some "checkEL3"
  | ``SimdAccess.checkCptr => some "checkCptr"
  | ``SimdAccess.checkFpen => some "checkFpen"
  | ``SimdAccess.checkStreaming => some "checkStreaming"
  | ``SimdAccess.checkAdvSimd => some "checkAdvSimd"
  | ``SimdAccess.streamingTrap => some "streamingTrap"
  | ``VectorEnable.askEL0Mode => some "askEL0Mode"
  | ``VectorEnable.queryMode => some "queryMode"
  | ``VectorEnable.askEnabled => some "askEnabled"
  | ``SimdLength.lengthSetup => some "lengthSetup"
  | _ => none

private meta def factPrefix : Name → Option String
  | ``Prog.Writes => some "writes"
  | ``Prog.Calls => some "calls"
  | ``Prog.ChoiceSites => some "choices"
  | ``Prog.NoRaise => some "noRaise"
  | _ => none

private meta def foldrRule (fact : Name) : Option Name :=
  if fact == ``Prog.Writes then some ``BtiStep.bumps_writes
  else if fact == ``Prog.Calls then some ``BtiStep.bumps_calls
  else if fact == ``Prog.ChoiceSites then some ``BtiStep.bumps_choices
  else if fact == ``Prog.NoRaise then some ``BtiStep.bumps_noRaise
  else none

/-- Normalize a program head without expanding the wrappers that have compositional facts. -/
private meta partial def expose (e : Expr) (fuel : Nat := 400) : MetaM Expr := do
  if fuel = 0 then throwError "SIMD effect head normalization exhausted its fuel"
  let e ← whnfCore e
  if let .proj name field value := e then
    let value' ← expose value (fuel - 1)
    if value' == value then return e
    else return ← expose (.proj name field value') (fuel - 1)
  let some head := e.getAppFn.constName? | return e
  if (wrapperSuffix head).isSome || LiftableCheck.stopHeads.contains head || head == ``List.foldr
      then return e
  if (← getEnv).isConstructor head || (← isMatcher head) then return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | none => return e
  | some e' => expose e' (fuel - 1)

/-- Advance one program-fact goal using a wrapper lemma or one outer program constructor. -/
elab "simd_effect_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  let some fact := target.getAppFn.constName? | throwError "not a program fact"
  let some factName := factPrefix fact | throwError "not a program fact"
  let args := target.getAppArgs
  let program ← expose args.back!
  let some head := program.getAppFn.constName? | throwError "program has no exposed head"
  let target' := mkAppN target.getAppFn (args.pop.push program)
  let updated ← goal.replaceTargetDefEq target'
  replaceMainGoal [updated]
  if let some suffix := wrapperSuffix head then
    let rule := Name.str `IsaWitness.Std.SimdEffectFacts (factName ++ "_" ++ suffix)
    unless (← getEnv).contains rule do throwError "no {factName} rule for {head}"
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))
  else if head == ``List.foldr then
    let some rule := foldrRule fact | throwError "unsupported foldr program fact"
    replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels rule))
  else if (← getEnv).isConstructor head then
    evalTactic (← `(tactic| constructor))
  else if head == ``ite || head == ``dite || head == ``cond || (← isMatcher head) then
    evalTactic (← `(tactic| split))
  else throwError "unsupported SIMD program head {head}"

macro "simd_effects_auto" : tactic =>
  `(tactic| repeat' (first
    | assumption
    | simd_effect_step
    | fp_close
    | kind_close
    | (simp only [Call.kind, Mem.Call.kind, Exc.kind, List.mem_cons, List.mem_singleton,
                  List.mem_append,
        or_true, true_or, reduceCtorEq]; done)
    | (intro _)
    | decide))

macro "simd_effects_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals simd_effects_auto))

end IsaWitness.Std.UserView.SimdEffectsAuto
