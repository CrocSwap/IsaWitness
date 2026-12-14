/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadTactics

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteSystemRead
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#replay_table system_read [
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM0_EL2_SysRegRead_0960f12de90321b6
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM1_EL2_SysRegRead_d5133d205dd80497
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM2_EL2_SysRegRead_cd39f13f6feef099
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM3_EL2_SysRegRead_3655c8ba5ed54616
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM4_EL2_SysRegRead_2c47261ee8f811ec
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM5_EL2_SysRegRead_b3b860d951143744
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM6_EL2_SysRegRead_a456f2178fffbd2a
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MPAMVPM7_EL2_SysRegRead_7f9fcda98e26326e
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg6 from 64 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
