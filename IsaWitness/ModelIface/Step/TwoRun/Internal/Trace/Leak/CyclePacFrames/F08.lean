/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.Shims

/-! Single-command projection frame `pacFrame_el3prio` for `CyclePacCalls` (G7 compliant). -/


variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

source_success_projection_frame pacFrame_el3prio :
  (fun (_ : Unit) => EL3SDDUndefPriority ()) using (fun (s : SequentialState Regs
    oracleChoiceSource) => (s.mem, s.events, s.cycleCount, s.sailOutput))

end IsaWitness.Std.Leak
end
