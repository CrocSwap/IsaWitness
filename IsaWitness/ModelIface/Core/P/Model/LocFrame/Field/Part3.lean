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

/-- `field_frame` at `RField.FPSR` (D705 split). -/
theorem field_frame_c15 (m : Loc) (h : (Loc.field .FPSR).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .FPSR).copy src dst) = (Loc.field .FPSR).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.FPCR` (D705 split). -/
theorem field_frame_c16 (m : Loc) (h : (Loc.field .FPCR).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .FPCR).copy src dst) = (Loc.field .FPCR).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«_ZT0»` (D705 split). -/
theorem field_frame_c17 (m : Loc) (h : (Loc.field .«_ZT0»).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .«_ZT0»).copy src dst) = (Loc.field .«_ZT0»).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«_ZA»` (D705 split). -/
theorem field_frame_c18 (m : Loc) (h : (Loc.field .«_ZA»).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .«_ZA»).copy src dst) = (Loc.field .«_ZA»).copy src dst := by
  cases m <;> frame_case

/-- `field_frame` at `RField.«_FFR»` (D705 split). -/
theorem field_frame_c19 (m : Loc) (h : (Loc.field .«_FFR»).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.field .«_FFR»).copy src dst) = (Loc.field .«_FFR»).copy src dst := by
  cases m <;> frame_case

end IsaWitness.Std
