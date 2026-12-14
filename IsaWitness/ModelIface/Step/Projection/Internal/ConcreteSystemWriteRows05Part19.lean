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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.PIRE0_EL1_SysRegWrite_40d0f1452720482a
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 10, 5, 7, 7, 11, 10, 49, 66, 10, 57, 8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8,
      10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 49, 56, 11, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 56, 11, 10, 10, 49, 8, 6, 7,
      11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 49, 5, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.RGSR_EL1_SysRegWrite_bd35adfccbaf05b5
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7,
      11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 7, 11, 49, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11,
      10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.SMCR_EL1_SysRegWrite_2f584a7beafe4537
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 49, 66, 10, 57, 8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66,
      10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 49,
      56, 11, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10,
      7, 9, 11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 56, 11, 10,
      10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 11, 49, 10, 49, 5, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.SMCR_EL1_SysRegWrite_8e1c739345d9c5c4
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      11, 49, 10, 10, 49, 10, 7, 7, 11, 49, 10, 10, 49, 10, 7, 7, 11, 49, 10, 10, 50, 7, 11, 10,
      10, 50, 7, 11, 56, 49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 49, 66, 10, 57,
      8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5,
      7, 7, 8, 7, 50, 10, 49, 5, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9,
      11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56,
      49, 11, 10, 49, 5, 10, 49, 5, 11, 11, 49, 10, 49, 5, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5 from 76 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
