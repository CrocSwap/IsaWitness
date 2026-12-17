/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.CycleEnd.Kit
public import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
/-!
# `CycleEnd.Slice1`: `CycAg` for the callees of `CheckForPMUOverflow` and `AArch64_PMUCycle`

Kernel-checked by `#scoped_call_slice` with `cyc_step`. `Halt` and the guarded callers are skipped:
they are proved under `PmeOff` by hand.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.RegisterAgreement

namespace IsaWitness.Std.Debug.CycleEnd
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
@[expose] public section

#scoped_call_slice ArmFull.Functions.CheckForPMUOverflow using CycAg
  as IsaWitness.Std.Debug.CycleEnd.Auto
  reusing []
  inlining [ArmFull.Functions.Halt]
  take 200 callees_only by cyc_step

#scoped_call_slice ArmFull.Functions.AArch64_PMUCycle using CycAg
  as IsaWitness.Std.Debug.CycleEnd.Auto
  reusing []
  inlining [ArmFull.Functions.Halt,
    ArmFull.Functions.CheckForPMUOverflow]
  take 200 callees_only by cyc_step

end
end IsaWitness.Std.Debug.CycleEnd
