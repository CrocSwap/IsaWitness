/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memAtomic128_bigEndCfg
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Core.P: success-path `bigEndCfg` frame of `AArch64_SetExclusiveMonitors`. -/

public section
namespace IsaWitness.ModelIface.Core.P.MemCallAcc

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core
open IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg (bigEndCfg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.ModelIface.Core.P.MemCallAcc.bigEndCfg_occ,\
  IsaWitness.ModelIface.Core.P.MemCallAcc.abort_bigEndCfg,\
  IsaWitness.ModelIface.Core.P.MemCallAcc.translate_bigEndCfg" in
source_success_projection_frame setExcl_bigEndCfg :
  (fun (va : BitVec 64) (size : Int) =>
    AArch64_SetExclusiveMonitors va size) using bigEndCfg

end IsaWitness.ModelIface.Core.P.MemCallAcc
end
