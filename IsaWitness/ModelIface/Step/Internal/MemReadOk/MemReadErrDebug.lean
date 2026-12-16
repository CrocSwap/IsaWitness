/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrLeavesB
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.MemReadErrDebug`: `errCoreProj` frames for breakpoint/watchpoint matchers
-/

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions
public section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace IsaWitness.Std.Mem.MemReadOk

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore,\
   IsaWitness.Std.Mem.MemReadOk.takeExc_ec,\
   IsaWitness.Std.Mem.MemReadOk.abort_ec,\
   IsaWitness.Std.Mem.MemReadOk.failTx_ec"

source_success_projection_frame numBP_ec :
  fun (u : Unit) => NumBreakpointsImplemented u using errCoreProj
source_success_projection_frame numWP_ec :
  fun (u : Unit) => NumWatchpointsImplemented u using errCoreProj
source_success_projection_frame isBPEnabled_ec :
  fun (n : Nat) => IsBreakpointEnabled n using errCoreProj
source_success_projection_frame isWPEnabled_ec :
  fun (n : Nat) => IsWatchpointEnabled n using errCoreProj
source_success_projection_frame bpMatch_ec :
  fun (n : Nat) (va : BitVec 64) (acc : AccessDescriptor) (sz : Int) =>
    AArch64_BreakpointMatch n va acc sz using errCoreProj
source_success_projection_frame wpMatch_ec :
  fun (n : Nat) (va : BitVec 64) (sz : Int) (acc : AccessDescriptor) =>
    AArch64_WatchpointMatch n va sz acc using errCoreProj

end IsaWitness.Std.Mem.MemReadOk
end
