/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.UserView.EffectsAuto
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.ExclPairLoad
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Lean Meta Elab Tactic
open IsaWitness.Std IsaWitness.Std.EodCases IsaWitness.Std.LdstKit.ExclStoreCU

namespace IsaWitness.Std.UserView.ExclusiveEffectsAuto

-- CORE: compose each effect through constrained-unpredictable dispatch without duplicating its
-- continuation.
theorem eod_writes {ws : List Loc} {p : Prog} (bti : Bool) (h : p.Writes ws) :
    (eodW bti p).Writes ws := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

theorem eod_calls {cs : List CallKind} {p : Prog} (bti : Bool)
    (branch : CallKind.branchTargetException ∈ cs) (h : p.Calls cs) :
    (eodW bti p).Calls cs := by
  cases bti
  · exact h
  · exact .test (.call (fun _ => branch) fun _ => h) h

theorem eod_choices {ks : List Nat} {p : Prog} (bti : Bool) (h : p.ChoiceSites ks) :
    (eodW bti p).ChoiceSites ks := by
  cases bti
  · exact h
  · exact .test (.call fun _ => h) h

theorem cu_writes {ws : List Loc} (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (h : ∀ b, (k b).Writes ws) : (cuStep site overlap bti k).Writes ws := by
  cases overlap
  · exact h false
  · refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eod_writes bti .raise

theorem cu_calls {cs : List CallKind} (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (branch : CallKind.branchTargetException ∈ cs) (h : ∀ b, (k b).Calls cs) :
    (cuStep site overlap bti k).Calls cs := by
  cases overlap
  · exact h false
  · refine .choose fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eod_calls bti branch .raise

theorem cu_choices {ks : List Nat} (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (member : site ∈ ks) (h : ∀ b, (k b).ChoiceSites ks) :
    (cuStep site overlap bti k).ChoiceSites ks := by
  cases overlap
  · exact h false
  · refine .choose member fun rank => ?_
    cases LdstKit.pairAction rank <;> first | exact h _ | exact eod_choices bti .raise

private meta def rule : Name → Name → Option Name
  | ``cuStep, ``Prog.Writes => some ``cu_writes
  | ``cuStep, ``Prog.Calls => some ``cu_calls
  | ``cuStep, ``Prog.ChoiceSites => some ``cu_choices
  | ``eodW, ``Prog.Writes => some ``eod_writes
  | ``eodW, ``Prog.Calls => some ``eod_calls
  | ``eodW, ``Prog.ChoiceSites => some ``eod_choices
  | _, _ => none

elab "exclusive_effect_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  let some fact := target.getAppFn.constName? | throwError "expected a program effect"
  unless [``Prog.Writes, ``Prog.Calls, ``Prog.ChoiceSites].contains fact do
    throwError "expected a compositional effect"
  let args := target.getAppArgs
  let program ← LiftableCheck.step args.back! (stop := fun head => (rule head fact).isSome)
  let some head := program.getAppFn.constName? | throwError "program has no visible head"
  let some theoremName := rule head fact | throwError "no compositional rule for {head}"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push program))
  replaceMainGoal (← updated.apply (← mkConstWithFreshMVarLevels theoremName))

macro "exclusive_effects_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | exclusive_effect_step | effect_step)))

end IsaWitness.Std.UserView.ExclusiveEffectsAuto
