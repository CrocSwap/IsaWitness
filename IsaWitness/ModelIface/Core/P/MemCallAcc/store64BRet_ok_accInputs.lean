module
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.P.MemCallAcc.Leaves
/-! Core.P (D641 follow-up, lane-c): the success-path `accInputs` frame of
`MemStore64BWithRet`, in the pattern of the six D641 frames. -/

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
source_success_projection_frame store64BRet_ok_accInputs :
  (fun (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor) =>
          MemStore64BWithRet va v acc) using accInputs

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
