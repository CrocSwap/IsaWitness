/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.SystemProjection
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.SystemWriteOverlap
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
public section

theorem compatible_of_no_vlow {V W : List Loc}
    (full : ∀ i, Loc.vlow i ∉ W) : OverlapOK V W := by
  intro l _ w hw ho
  unfold overlap at ho
  split at ho
  next => exact (full _ (by assumption)).elim
  next =>
    cases beq_iff_eq.mp ho
    exact Or.inr ⟨_, rfl, rfl⟩
  next => exact Or.inl (beq_iff_eq.mp ho)

theorem systemWriteClass_full (i : Fin 32) : Loc.vlow i ∉ writeClass systemProfile := by
  let allowed : Loc → Bool
    | .vlow _ => false
    | _ => true
  have checked : (writeClass systemProfile).all allowed = true := by decide
  intro member
  exact Bool.noConfusion (List.all_eq_true.mp checked _ member)

theorem systemWriteClass_compatible (V : List Loc) : OverlapOK V (writeClass systemProfile) :=
  compatible_of_no_vlow systemWriteClass_full


end
end IsaWitness.Std.UserView.SystemWriteOverlap
