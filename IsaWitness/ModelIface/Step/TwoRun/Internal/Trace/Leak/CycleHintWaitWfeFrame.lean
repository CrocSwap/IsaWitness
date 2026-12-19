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
source_success_projection_frame wfe_frame :
  (Hint_WFE (Int.shiftl 1 64) .WFxType_WFE) using waitFrameView
end
