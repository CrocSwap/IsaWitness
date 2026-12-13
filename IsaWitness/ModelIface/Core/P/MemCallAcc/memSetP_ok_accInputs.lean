module
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.P.MemCallAcc.Leaves
/-! Core.P (D641): the success-path `accInputs` frames of `Mem_read`, `Mem_read__1`, `Mem_set`,
`Mem_set__1`, `AArch64_SetExclusiveMonitors`, `AArch64_ExclusiveMonitorsPass`; v10
`Cycle/Proof/S3CallsQLSFrames1/2` verbatim, minus its `import all`s. -/

public section
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Cycle.Proof.S3CallsQ.translateAddress_ok_accInputs,\
    IsaWitness.Std.Cycle.Proof.S3CallsQ.abort_ok_accInputs" in
source_success_projection_frame memSetP_ok_accInputs :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (p : Bool) (v : BitVec (size * 8)) =>
    Mem_set__1 va size acc p v) using accInputs

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
