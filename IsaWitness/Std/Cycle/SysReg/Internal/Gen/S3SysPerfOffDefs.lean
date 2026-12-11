/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# Sysreg generator: EL0 performance-monitor access off at every state

Definitions only (charter H6). `PerfOffAt W sX`: `PerfUserAccessOff` at each `ExecInvW W sX` state (boss decision D3). Bridge: `S3SysQB.perfOffAt_of_start`.
-/

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- (boss decision on D3, PMZR) EL0 access to the performance monitors stays disabled on every state of the
execution: the L5 kernel-contract premise `PerfUserAccessOff` (Schema v2.5c) at each `ExecInvW` state. An explicit
premise of the roots that read `PMUSERENR_EL0`, until the S3HypBase config field and its bridge land. -/
def PerfOffAt (W : Footprint) (sX : State) : Prop :=
  ∀ u : State, ExecInvW W sX u → PerfUserAccessOff u

end IsaWitness.Std.Cycle.Proof.SysGen
