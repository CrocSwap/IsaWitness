module
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.P.MemCallAcc.abort_ok_accInputs
/-! Core.P (D888/D889): shared `accInputs` success-frame leaf for `AArch64_TranslateAddress`,
reused by the `MemCallAcc` memory-operation frames so translation is not re-proved 9 times. -/

public section
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Cycle.Proof.S3CallsQ.abort_ok_accInputs" in
source_success_projection_frame translateAddress_ok_accInputs :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) =>
          AArch64_TranslateAddress va acc aligned size) using accInputs

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
