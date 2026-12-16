/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.S2Ok
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! # `CallFootprintOk.S1WalkOk`: unconditional OK-path `cfg5Proj` framing on `AArch64_S1Walk` -/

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
   IsaWitness.Std.Mem.CallFootprintOk.s2Translate_cfg5" in
source_success_projection_frame s1Walk_cfg5 :
  fun (x0 : FaultRecord) (x1 : S1TTWParams) (x2 : BitVec 64) (x3 : Regime)
      (x4 : AccessDescriptor) (x5 : Nat) =>
    AArch64_S1Walk x0 x1 x2 x3 x4 x5 using cfg5Proj

end IsaWitness.Std.Mem.CallFootprintOk
