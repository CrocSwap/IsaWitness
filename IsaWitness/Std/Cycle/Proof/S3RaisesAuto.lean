/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public meta import IsaWitness.Std.Kit.LiftableCheck
public import IsaWitness.Std.Cycle.Proof.S3FormInst

/-!
# S3 (c): a tactic for `Prog.Raises allowedKinds`

The bundles certify writes, calls, choice sites and a no-raise flag, but not raise kinds (`raiseKinds` is left at
"every kind"). `raises_cases` proves `Prog.Raises allowedKinds` for every case program of a specification, with the
same structural stepper the bundles use (`LiftableCheck.step`), closing each `raise` by computing its kind.
-/

open Lean Meta Elab Tactic
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.S3RaisesAuto

/-- Put the program of a `Prog.Raises` goal in head normal form. -/
elab "raises_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.getAppFn.isConstOf ``Prog.Raises do throwError "raises_head: not a raise-kind goal"
  let args := t.getAppArgs
  let p := args.back!
  let p' ← LiftableCheck.step p
  if p' == p then throwError "raises_head: already in head form"
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'))]

/-- `constructor`, only on a `Prog.Raises` goal. -/
elab "raises_ctor" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  unless t.getAppFn.isConstOf ``Prog.Raises do throwError "raises_ctor: not a raise-kind goal"
  evalTactic (← `(tactic| constructor))

macro "raises_step" : tactic =>
  `(tactic| (first
    | raises_ctor
    | (simp only [RaiseKind.of, allowedKinds_eq, List.mem_cons, List.mem_singleton, reduceCtorEq, or_true, true_or,
        or_false, List.not_mem_nil]; done)
    | (intro _)
    | raises_head
    | split))

/-- `Prog.Raises allowedKinds` over every case of a specification. -/
macro "raises_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' raises_step))

end IsaWitness.Std.Cycle.Proof.S3RaisesAuto
