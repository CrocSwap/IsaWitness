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

theorem pstate_frame (f : PField) (m : Loc) (h : (Loc.pstate f).overlaps m = false) (src dst : Regs) :
    m.copy dst ((Loc.pstate f).copy src dst) = (Loc.pstate f).copy src dst := by
  cases f <;> cases m <;> frame_case

end IsaWitness.Std
