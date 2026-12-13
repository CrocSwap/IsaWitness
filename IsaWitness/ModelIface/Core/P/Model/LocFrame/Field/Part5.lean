/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.CaseTactic

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

/-- `field_frame` at `RField.ShouldAdvanceSS` (D705 split). -/
theorem field_frame_c25 (m : Loc) (h : (Loc.field .ShouldAdvanceSS).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .ShouldAdvanceSS).copy src dst) = (Loc.field .ShouldAdvanceSS).copy src
        dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.ShouldAdvanceIT` (D705 split). -/
theorem field_frame_c26 (m : Loc) (h : (Loc.field .ShouldAdvanceIT).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .ShouldAdvanceIT).copy src dst) = (Loc.field .ShouldAdvanceIT).copy src
        dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.PMULastThresholdValue` (D705 split). -/
theorem field_frame_c27 (m : Loc) (h : (Loc.field .PMULastThresholdValue).overlaps m = false) (src
    dst : Regs) :
    m.copy dst ((Loc.field .PMULastThresholdValue).copy src dst) = (Loc.field
        .PMULastThresholdValue).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.PMUEventAccumulator` (D705 split). -/
theorem field_frame_c28 (m : Loc) (h : (Loc.field .PMUEventAccumulator).overlaps m = false) (src dst
    : Regs) :
    m.copy dst ((Loc.field .PMUEventAccumulator).copy src dst) = (Loc.field
        .PMUEventAccumulator).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.VariantImplemented` (D705 split). -/
theorem field_frame_c29 (m : Loc) (h : (Loc.field .VariantImplemented).overlaps m = false) (src dst
    : Regs) :
    m.copy dst ((Loc.field .VariantImplemented).copy src dst) = (Loc.field .VariantImplemented).copy
        src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.FeatureImpl` (D705 split). -/
theorem field_frame_c30 (m : Loc) (h : (Loc.field .FeatureImpl).overlaps m = false) (src dst : Regs)
    :
    m.copy dst ((Loc.field .FeatureImpl).copy src dst) = (Loc.field .FeatureImpl).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
