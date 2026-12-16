/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Internal.MemReadOk.MemReadErrS1Walk
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `MemReadOk.MemReadErrTrans`: `errCoreProj` frames for `S1Translate` / `FullTranslate`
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
   IsaWitness.Std.Mem.MemReadOk.s2Translate_ec,\
   IsaWitness.Std.Mem.MemReadOk.s1Walk_ec" in
source_success_projection_frame s1Translate_ec :
  fun (x0 : FaultRecord) (x1 : Regime) (x2 : BitVec 64) (x3 : Bool) (x4 : AccessDescriptor) =>
    AArch64_S1Translate x0 x1 x2 x3 x4 using errCoreProj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.MemReadOk.occLabel_errCore,\
   IsaWitness.Std.Mem.MemReadOk.takeExc_ec,\
   IsaWitness.Std.Mem.MemReadOk.abort_ec,\
   IsaWitness.Std.Mem.MemReadOk.failTx_ec,\
   IsaWitness.Std.Mem.MemReadOk.paMax_ec,\
   IsaWitness.Std.Mem.MemReadOk.blockBbm_ec,\
   IsaWitness.Std.Mem.MemReadOk.gpc_ec,\
   IsaWitness.Std.Mem.MemReadOk.s2Translate_ec,\
   IsaWitness.Std.Mem.MemReadOk.s1Translate_ec" in
source_success_projection_frame fullTranslate_ec :
  fun (x0 : BitVec 64) (x1 : AccessDescriptor) (x2 : Bool) =>
    AArch64_FullTranslate x0 x1 x2 using errCoreProj

end IsaWitness.Std.Mem.MemReadOk
end
