module
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memSetP_ok_accInputs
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

/-- The non-pair store uses exactly the pair wrapper with the pair flag cleared. -/
theorem memSet_ok_accInputs (va : BitVec 64) (size : Nat) (acc : AccessDescriptor)
    (v : BitVec (size * 8)) : SuccessFrame.Preserves accInputs (Mem_set va size acc v) :=
  memSetP_ok_accInputs va size acc false v

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
