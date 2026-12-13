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

/-- `field_frame` at `RField.SP_EL2` (D705 split). -/
theorem field_frame_c05 (m : Loc) (h : (Loc.field .SP_EL2).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .SP_EL2).copy src dst) = (Loc.field .SP_EL2).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.SP_EL1` (D705 split). -/
theorem field_frame_c06 (m : Loc) (h : (Loc.field .SP_EL1).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .SP_EL1).copy src dst) = (Loc.field .SP_EL1).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.SP_EL0` (D705 split). -/
theorem field_frame_c07 (m : Loc) (h : (Loc.field .SP_EL0).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .SP_EL0).copy src dst) = (Loc.field .SP_EL0).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«__mpam_vpmr_max»` (D705 split). -/
theorem field_frame_c08 (m : Loc) (h : (Loc.field .«__mpam_vpmr_max»).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .«__mpam_vpmr_max»).copy src dst) = (Loc.field .«__mpam_vpmr_max»).copy
        src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«__BranchTaken»` (D705 split). -/
theorem field_frame_c09 (m : Loc) (h : (Loc.field .«__BranchTaken»).overlaps m = false) (src dst :
    Regs) :
    m.copy dst ((Loc.field .«__BranchTaken»).copy src dst) = (Loc.field .«__BranchTaken»).copy src
        dst := by
  cases m <;> frame_case

end IsaWitness.Std
