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

/-- `pstate_frame` at `PField.PM` (D705 split). -/
theorem pstate_frame_c09 (m : Loc) (h : (Loc.pstate .PM).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .PM).copy src dst) = (Loc.pstate .PM).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.PPEND` (D705 split). -/
theorem pstate_frame_c10 (m : Loc) (h : (Loc.pstate .PPEND).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .PPEND).copy src dst) = (Loc.pstate .PPEND).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.BTYPE` (D705 split). -/
theorem pstate_frame_c11 (m : Loc) (h : (Loc.pstate .BTYPE).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .BTYPE).copy src dst) = (Loc.pstate .BTYPE).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.ZA` (D705 split). -/
theorem pstate_frame_c12 (m : Loc) (h : (Loc.pstate .ZA).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .ZA).copy src dst) = (Loc.pstate .ZA).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.SM` (D705 split). -/
theorem pstate_frame_c13 (m : Loc) (h : (Loc.pstate .SM).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .SM).copy src dst) = (Loc.pstate .SM).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.ALLINT` (D705 split). -/
theorem pstate_frame_c14 (m : Loc) (h : (Loc.pstate .ALLINT).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .ALLINT).copy src dst) = (Loc.pstate .ALLINT).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.SS` (D705 split). -/
theorem pstate_frame_c15 (m : Loc) (h : (Loc.pstate .SS).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .SS).copy src dst) = (Loc.pstate .SS).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.IL` (D705 split). -/
theorem pstate_frame_c16 (m : Loc) (h : (Loc.pstate .IL).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .IL).copy src dst) = (Loc.pstate .IL).copy src dst := by
  cases m <;> frame_case

/-- `pstate_frame` at `PField.EL` (D705 split). -/
theorem pstate_frame_c17 (m : Loc) (h : (Loc.pstate .EL).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate .EL).copy src dst) = (Loc.pstate .EL).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
