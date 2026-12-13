module
public import IsaWitness.ModelIface.Core.P.MemCallAcc.alignmentFault_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.abort_ok_accInputs
/-! Core.P (D641 follow-up, lane-c): the success-path `accInputs` frame of the `alignmentAbort`
exception call's run, `AlignmentFault acc >>= AArch64_Abort va`, by the success-frame bind law. -/

public section
namespace IsaWitness.Std.Cycle.Proof.S3CallsQ

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Kit.Core
set_option autoImplicit false

theorem alignmentAbort_ok_accInputs (va : BitVec 64) (acc : AccessDescriptor) :
    SuccessFrame.Preserves accInputs (do let f ← AlignmentFault acc; AArch64_Abort va f) :=
  SuccessFrame.bind_preserves accInputs _ _ (alignmentFault_ok_accInputs acc)
    (fun f => abort_ok_accInputs va f)

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
