/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Field
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.PState

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace IsaWitness.Std

/-- Copying `l` from any source leaves every location that `l` does not overlap as it was. -/
theorem Loc.copy_frame (l l' : Loc) (h : l.overlaps l' = false) (src dst : Regs) :
    Agree [l'] dst (l.copy src dst) := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  cases l
  case field f => exact field_frame f m h src dst
  case pstate f => exact pstate_frame f m h src dst
  all_goals cases m <;> frame_case


end IsaWitness.Std
