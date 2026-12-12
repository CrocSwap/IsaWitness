/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ErrorOrder
public import IsaWitness.Std.Cycle.Proof.S3ViewTSAuto
public meta import IsaWitness.Std.Kit.LiftableCheck
import all IsaWitness.Std.Base.Schema.Defs

open Lean Meta Elab Tactic
open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
open S3ViewTS
set_option autoImplicit false

/-- Expose one instruction step without reducing its register expression. -/
elab "order_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.getAppFn.isConstOf ``ErrorOrder || t.getAppFn.isConstOf ``Prog.Calls ||
      t.getAppFn.isConstOf ``Prog.Raises do throwError "expected an ordering or suffix obligation"
  let args := t.getAppArgs
  let p := args.back!
  let next ← IsaWitness.Std.UserView.LiftableCheck.step p
  if next == p then throwError "constructor already exposed"
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push next))]

public theorem order_set {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)}
    {k : Prog} (hc : k.Calls []) (hr : k.Raises []) : ErrorOrder (.setRegs g fp fr k) :=
  Or.inr ⟨hc, hr⟩

public theorem order_see {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)}
    {k : Prog} (h : fp = [.bInt .SEE]) (hk : ErrorOrder k) : ErrorOrder (.setRegs g fp fr k) :=
  Or.inl ⟨h, hk⟩

public theorem order_call {α : Type} {c : State → Call α} {k : α → Prog}
    (h : ∀ s, ¬ PartTakenTerm (c s)) (hk : ∀ v, ErrorOrder (k v)) : ErrorOrder (.call c k) :=
  Or.inl ⟨h, hk⟩

public theorem order_last {α : Type} {c : State → Call α} {k : α → Prog}
    (h : ∀ s, PartTakenTerm (c s)) (hk : ∀ v, (k v).Calls [] ∧ (k v).Raises []) :
    ErrorOrder (.call c k) := Or.inr ⟨h, hk⟩

macro "order_step" : tactic =>
  `(tactic| (first
    | intro _
    | order_head
    | (refine order_see ?_ ?_; (· rfl))
    | refine order_set ?_ ?_
    | (refine order_call ?_ ?_; (· intro _; exact not_term_of_termB _ rfl))
    | (refine order_last ?_ ?_; (· intro _; exact term_of_termB _ rfl))
    | rw [ErrorOrder]
    | constructor
    | split))

macro "error_order_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' order_step))

end IsaWitness.Std.Cycle.Proof

