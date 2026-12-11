/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleHintWaitChecks
import IsaWitness.Std.Kit.Tools.ProjectionFrame

open Sail ArmFull ArmFull.Functions

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000
set_option isawitness.sourceFrame.noReturnFacts "hintEndInstruction_never,hintWfxTrap_never,hintFailTransaction_never"
source_success_projection_frame wfe_frame :
  (Hint_WFE (Int.shiftl 1 64) .WFxType_WFE) using waitFrameView
