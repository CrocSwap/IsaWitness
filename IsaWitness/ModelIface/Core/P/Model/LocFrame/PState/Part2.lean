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

/-- `pstate_frame` at `PField.nRW` (D705 split). -/
theorem pstate_frame_c18 (m : Loc) (h : (Loc.pstate .nRW).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .nRW).copy src dst) = (Loc.pstate .nRW).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.SP` (D705 split). -/
theorem pstate_frame_c19 (m : Loc) (h : (Loc.pstate .SP).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .SP).copy src dst) = (Loc.pstate .SP).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.Q` (D705 split). -/
theorem pstate_frame_c20 (m : Loc) (h : (Loc.pstate .Q).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .Q).copy src dst) = (Loc.pstate .Q).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.GE` (D705 split). -/
theorem pstate_frame_c21 (m : Loc) (h : (Loc.pstate .GE).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .GE).copy src dst) = (Loc.pstate .GE).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.SSBS` (D705 split). -/
theorem pstate_frame_c22 (m : Loc) (h : (Loc.pstate .SSBS).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .SSBS).copy src dst) = (Loc.pstate .SSBS).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.IT` (D705 split). -/
theorem pstate_frame_c23 (m : Loc) (h : (Loc.pstate .IT).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .IT).copy src dst) = (Loc.pstate .IT).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.J` (D705 split). -/
theorem pstate_frame_c24 (m : Loc) (h : (Loc.pstate .J).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .J).copy src dst) = (Loc.pstate .J).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.T` (D705 split). -/
theorem pstate_frame_c25 (m : Loc) (h : (Loc.pstate .T).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .T).copy src dst) = (Loc.pstate .T).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.E` (D705 split). -/
theorem pstate_frame_c26 (m : Loc) (h : (Loc.pstate .E).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .E).copy src dst) = (Loc.pstate .E).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.M` (D705 split). -/
theorem pstate_frame_c27 (m : Loc) (h : (Loc.pstate .M).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .M).copy src dst) = (Loc.pstate .M).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
