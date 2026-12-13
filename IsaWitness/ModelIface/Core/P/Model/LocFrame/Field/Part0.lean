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

/-- `field_frame` at `RField.«__emulator_termination_opcode»` (D705 split). -/
theorem field_frame_c00 (m : Loc) (h : (Loc.field .«__emulator_termination_opcode»).overlaps m =
    false) (src dst : Regs) :
    m.copy dst ((Loc.field .«__emulator_termination_opcode»).copy src dst) = (Loc.field
        .«__emulator_termination_opcode»).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.PMEVCNTSVR_EL1` (D705 split). -/
theorem field_frame_c01 (m : Loc) (h : (Loc.field .PMEVCNTSVR_EL1).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .PMEVCNTSVR_EL1).copy src dst) = (Loc.field .PMEVCNTSVR_EL1).copy src dst
        := by
  cases m <;> frame_case

/-- `field_frame` at `RField.SPESampleCounter` (D705 split). -/
theorem field_frame_c02 (m : Loc) (h : (Loc.field .SPESampleCounter).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .SPESampleCounter).copy src dst) = (Loc.field .SPESampleCounter).copy src
        dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.SPERecordData` (D705 split). -/
theorem field_frame_c03 (m : Loc) (h : (Loc.field .SPERecordData).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .SPERecordData).copy src dst) = (Loc.field .SPERecordData).copy src dst
        := by
  cases m <;> frame_case

/-- `field_frame` at `RField.SP_EL3` (D705 split). -/
theorem field_frame_c04 (m : Loc) (h : (Loc.field .SP_EL3).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .SP_EL3).copy src dst) = (Loc.field .SP_EL3).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
