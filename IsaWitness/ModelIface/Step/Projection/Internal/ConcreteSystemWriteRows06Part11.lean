/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#replay_table system_write [
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7
    , #[10, 66, 10, 57, 10, 5, 7, 11, 56, 10, 10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7,
      7, 11, 10, 2, 7, 7, 7, 11, 10, 5, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd
    , #[10, 66, 10, 57, 10, 5, 7, 11, 56, 10, 10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7,
      7, 11, 10, 2, 7, 7, 7, 11, 10, 5, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f
    , #[10, 66, 10, 57, 10, 5, 7, 11, 56, 10, 10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7,
      7, 11, 10, 2, 7, 7, 7, 11, 10, 5, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb
    , #[10, 66, 10, 57, 10, 5, 7, 11, 56, 10, 10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7,
      7, 11, 10, 2, 7, 7, 7, 11, 10, 5, 10, 49, 5, 56])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6 from 44 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
