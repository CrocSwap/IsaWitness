/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LS64Frame
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Core.P: success-path `UserView.readCfg` frame of `MemLoad64B`. -/

public section
namespace IsaWitness.ModelIface.Core.P.MemCallAcc

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.UserView.readCfg_occ,IsaWitness.Std.UserView.abort_readCfg,\
  IsaWitness.Std.UserView.translate_readCfg" in
source_success_projection_frame memLoad64B_readCfg :
  (fun (va : BitVec 64) (acc : AccessDescriptor) => MemLoad64B va acc) using readCfg

end IsaWitness.ModelIface.Core.P.MemCallAcc
end
