/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrS2
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.MemReadErrS1Walk`: `errCoreProj` frame for `AArch64_S1Walk`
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
   IsaWitness.Std.Mem.MemReadOk.failTx_ec,\
   IsaWitness.Std.Mem.MemReadOk.paMax_ec,\
   IsaWitness.Std.Mem.MemReadOk.blockBbm_ec,\
   IsaWitness.Std.Mem.MemReadOk.gpc_ec,\
   IsaWitness.Std.Mem.MemReadOk.s2Translate_ec" in
source_success_projection_frame s1Walk_ec :
  fun (x0 : FaultRecord) (x1 : S1TTWParams) (x2 : BitVec 64) (x3 : Regime)
      (x4 : AccessDescriptor) (x5 : Nat) =>
    AArch64_S1Walk x0 x1 x2 x3 x4 x5 using errCoreProj

end IsaWitness.Std.Mem.MemReadOk
end
