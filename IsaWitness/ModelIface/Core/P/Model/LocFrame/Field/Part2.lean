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

/-- `field_frame` at `RField.Branchtypetaken` (D705 split). -/
theorem field_frame_c10 (m : Loc) (h : (Loc.field .Branchtypetaken).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .Branchtypetaken).copy src dst) = (Loc.field .Branchtypetaken).copy src
        dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«__ThisInstrEnc»` (D705 split). -/
theorem field_frame_c11 (m : Loc) (h : (Loc.field .«__ThisInstrEnc»).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .«__ThisInstrEnc»).copy src dst) = (Loc.field .«__ThisInstrEnc»).copy src
        dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«__SPE_LFSR»` (D705 split). -/
theorem field_frame_c12 (m : Loc) (h : (Loc.field .«__SPE_LFSR»).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .«__SPE_LFSR»).copy src dst) = (Loc.field .«__SPE_LFSR»).copy src dst :=
        by
  cases m <;> frame_case

/-- `field_frame` at `RField.SPESampleOpType` (D705 split). -/
theorem field_frame_c13 (m : Loc) (h : (Loc.field .SPESampleOpType).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .SPESampleOpType).copy src dst) = (Loc.field .SPESampleOpType).copy src
        dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.TSTATE` (D705 split). -/
theorem field_frame_c14 (m : Loc) (h : (Loc.field .TSTATE).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .TSTATE).copy src dst) = (Loc.field .TSTATE).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
