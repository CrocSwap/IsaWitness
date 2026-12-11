/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# Sysreg generator: EL0 system-PMU access off

Definitions only (charter H6). `SpmUserAccessOff s`: `MDSCR_EL1.EnSPM = 0`; `SpmOffAt W sX`: it at each `ExecInvW W sX` state (boss decision (a), batch-3 field). Bridge: `S3SysQB.spmOffAt_of_start`.
-/

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- (boss decision, SPM class; config field for signed batch 3) EL0 access to the system PMU is off:
`MDSCR_EL1.EnSPM = 0` (the Linux default). -/
def SpmUserAccessOff (s : State) : Prop :=
  _get_MDSCR_EL1_Type_EnSPM (Register.MDSCR_EL1.get s.regs) = 0#1

/-- `SpmUserAccessOff` at every `ExecInvW` state; the explicit premise of the roots that test `MDSCR_EL1.EnSPM`. -/
def SpmOffAt (W : Footprint) (sX : State) : Prop :=
  ∀ u : State, ExecInvW W sX u → SpmUserAccessOff u

end IsaWitness.Std.Cycle.Proof.SysGen
