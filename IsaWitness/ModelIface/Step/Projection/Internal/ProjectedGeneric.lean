/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Forms.Api
public import IsaWitness.ModelIface.Step.ProjectedForm
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false

/-- Generic projection theorem replacing all 43 per-form `Projected/*.lean` modules (D967):
any liftable form with `FormValid` satisfies `ProjectedForm P`, using only `toSpec`, `toEffects`,
and `framesOk` (zero dependence on `FormValid.step`). -/
theorem formValid_projStep {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (P : LiftProfile) {form : Form} {d : FormData form} (hv : FormValid d Q V)
    (hl : liftable P hv.toSpec hv.toEffects = true) :
    ProjectedForm P hv.toSpec :=
  fun I hV hov => liftable_projStep P hv.toSpec hv.toEffects hl I hV hov hv.framesOk

/-- Generic projection theorem over any `Forms.Api.Instance` (D967). -/
theorem instance_projStep {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (P : LiftProfile) (inst : IsaWitness.Forms.Api.Instance Q V)
    (form : Form) (d : FormData form) (hd : inst.data form = some d)
    (hl : liftable P (inst.valid form d hd).toSpec (inst.valid form d hd).toEffects = true) :
    ProjectedForm P (inst.valid form d hd).toSpec :=
  formValid_projStep P (inst.valid form d hd) hl

end IsaWitness.Std.UserView
