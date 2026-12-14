module
public import IsaWitness.ModelIface.Core.Interface.MemCallAcc
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memReadP_ok_accInputs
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

/-- On success the two size assertions hold, so their error strings are immaterial. -/
theorem memRead_ok_accInputs (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) :
    SuccessFrame.Preserves accInputs (Mem_read va size acc) := by
  intro s v t ok
  apply memReadP_ok_accInputs va size acc false s v t
  unfold Mem_read at ok
  unfold Mem_read__1
  cases h : (size == 1 || size == 2 || size == 4 || size == 8 || size == 16) with
  | false =>
    simp only [h, ArmFull.assert, PreSail.assert, Bool.false_eq_true, ite_false,
      bind, EStateM.bind, throw] at ok
    cases ok
  | true =>
    simp only [h, ArmFull.assert, PreSail.assert, ite_true] at ok ⊢
    exact ok

end IsaWitness.Std.Cycle.Proof.S3CallsQ
end
