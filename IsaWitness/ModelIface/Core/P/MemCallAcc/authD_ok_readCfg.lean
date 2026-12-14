/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-! Core.P: success-path `readCfg` frames of `AuthDA` and `AuthDB` (for LDRA). -/

public section
namespace IsaWitness.ModelIface.Core.P.MemCallAcc

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

source_success_projection_frame authDA_ok_readCfg :
  (fun (x y : BitVec 64) (c : Bool) => AuthDA x y c) using readCfg

source_success_projection_frame authDB_ok_readCfg :
  (fun (x y : BitVec 64) (c : Bool) => AuthDB x y c) using readCfg

end IsaWitness.ModelIface.Core.P.MemCallAcc
end
