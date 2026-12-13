/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView.CycleExecuteFrames
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- PMUEvent leaves the three debug words read by the cycle readiness queries unchanged.
source_projection_frame pmu_readinessDebug : fun (e : BitVec 16) => PMUEvent e
  using (fun s : State =>
    (Register._EDSCR.get s.regs, Register.BRBFCR_EL1.get s.regs, Register.BRBTS_EL1.get s.regs))

end IsaWitness.Std.UserView.CycleExecuteFrames
end
