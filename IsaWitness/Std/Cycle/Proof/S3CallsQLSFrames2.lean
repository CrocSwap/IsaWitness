module
public import ArmFull
public import Std.Data.ExtHashMap.Basic
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Kit.Memory.Defs.Security
public import IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.Std.Cycle.Proof.S3CallsQLSFrames1
import all Std.Data.ExtDHashMap.Basic
import all ArmFull
import all Std.Data.ExtHashMap.Basic
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Decision 181: success-path frames of `Mem_set__1`, `AArch64_SetExclusiveMonitors`, `AArch64_ExclusiveMonitorsPass` (see `S3CallsQLSKit`). -/

public section
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

source_success_projection_frame memSetP_ok_accInputs :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (p : Bool) (v : BitVec (size * 8)) =>
    Mem_set__1 va size acc p v) using accInputs

source_success_projection_frame setExclusive_ok_accInputs :
  (fun (va : BitVec 64) (size : Int) => AArch64_SetExclusiveMonitors va size) using accInputs

source_success_projection_frame exclusivePass_ok_accInputs :
  (fun (va : BitVec 64) (size : Int) => AArch64_ExclusiveMonitorsPass va size) using accInputs

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
