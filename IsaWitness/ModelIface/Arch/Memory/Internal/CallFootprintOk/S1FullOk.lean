/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.S1WalkOk
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `CallFootprintOk.S1FullOk`: unconditional OK-path `cfg5Proj` framing on S1 & `FullTranslate`
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.paMax_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.blockBBM_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.gpc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.s1Walk_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.s2Translate_cfg5" in
source_success_projection_frame s1Translate_cfg5 :
  fun (x0 : FaultRecord) (x1 : Regime) (x2 : BitVec 64) (x3 : Bool) (x4 : AccessDescriptor) =>
    AArch64_S1Translate x0 x1 x2 x3 x4 using cfg5Proj

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Mem.CallFootprintOk.abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.a32Abort_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.takeExc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.failTx_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.paMax_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.blockBBM_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.gpc_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.s1Translate_cfg5,\
   IsaWitness.Std.Mem.CallFootprintOk.s2Translate_cfg5" in
source_success_projection_frame fullTranslate_cfg5 :
  fun (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) =>
    AArch64_FullTranslate va acc a using cfg5Proj

end IsaWitness.Std.Mem.CallFootprintOk
