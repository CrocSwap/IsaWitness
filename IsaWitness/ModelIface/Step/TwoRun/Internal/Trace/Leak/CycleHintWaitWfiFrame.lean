/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.CycleHintWaitChecks
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail ArmFull ArmFull.Functions

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000
set_option isawitness.sourceFrame.noReturnFacts
  "hintEndInstruction_never,hintWfxTrap_never,hintFailTransaction_never"
source_success_projection_frame wfi_frame :
  (Hint_WFI (Int.shiftl 1 64) .WFxType_WFI) using waitFrameView
end
