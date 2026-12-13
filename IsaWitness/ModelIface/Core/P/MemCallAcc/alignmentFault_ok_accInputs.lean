module
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
/-! Core.P (D641 follow-up, lane-c): the success-path `accInputs` frame of `AlignmentFault`, in the
pattern of the six D641 frames. -/

public section
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

source_success_projection_frame alignmentFault_ok_accInputs :
  (fun (acc : AccessDescriptor) => AlignmentFault acc) using accInputs

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
