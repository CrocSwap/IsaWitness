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

/-- `pstate_frame` at `PField.D` (D705 split). -/
theorem pstate_frame_c00 (m : Loc) (h : (Loc.pstate .D).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .D).copy src dst) = (Loc.pstate .D).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.A` (D705 split). -/
theorem pstate_frame_c01 (m : Loc) (h : (Loc.pstate .A).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .A).copy src dst) = (Loc.pstate .A).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.I` (D705 split). -/
theorem pstate_frame_c02 (m : Loc) (h : (Loc.pstate .I).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .I).copy src dst) = (Loc.pstate .I).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.F` (D705 split). -/
theorem pstate_frame_c03 (m : Loc) (h : (Loc.pstate .F).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .F).copy src dst) = (Loc.pstate .F).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.EXLOCK` (D705 split). -/
theorem pstate_frame_c04 (m : Loc) (h : (Loc.pstate .EXLOCK).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .EXLOCK).copy src dst) = (Loc.pstate .EXLOCK).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.PAN` (D705 split). -/
theorem pstate_frame_c05 (m : Loc) (h : (Loc.pstate .PAN).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .PAN).copy src dst) = (Loc.pstate .PAN).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.UAO` (D705 split). -/
theorem pstate_frame_c06 (m : Loc) (h : (Loc.pstate .UAO).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .UAO).copy src dst) = (Loc.pstate .UAO).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.DIT` (D705 split). -/
theorem pstate_frame_c07 (m : Loc) (h : (Loc.pstate .DIT).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .DIT).copy src dst) = (Loc.pstate .DIT).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.TCO` (D705 split). -/
theorem pstate_frame_c08 (m : Loc) (h : (Loc.pstate .TCO).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .TCO).copy src dst) = (Loc.pstate .TCO).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
