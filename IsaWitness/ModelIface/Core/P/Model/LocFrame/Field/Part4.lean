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

/-- `field_frame` at `RField.BTypeCompatible` (D705 split). -/
theorem field_frame_c20 (m : Loc) (h : (Loc.field .BTypeCompatible).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .BTypeCompatible).copy src dst) = (Loc.field .BTypeCompatible).copy src
        dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.BTypeNext` (D705 split). -/
theorem field_frame_c21 (m : Loc) (h : (Loc.field .BTypeNext).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .BTypeNext).copy src dst) = (Loc.field .BTypeNext).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.RC` (D705 split). -/
theorem field_frame_c22 (m : Loc) (h : (Loc.field .RC).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .RC).copy src dst) = (Loc.field .RC).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.PhysicalCount` (D705 split). -/
theorem field_frame_c23 (m : Loc) (h : (Loc.field .PhysicalCount).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .PhysicalCount).copy src dst) = (Loc.field .PhysicalCount).copy src dst
        := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«_PC»` (D705 split). -/
theorem field_frame_c24 (m : Loc) (h : (Loc.field .«_PC»).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .«_PC»).copy src dst) = (Loc.field .«_PC»).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
