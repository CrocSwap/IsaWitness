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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_8025c4d237ad3c30
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_906fb8ee06808f75
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_90b97336851e0b89
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9967025452c01cd2
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9b9b8289286b389f
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9c52ba86b79d6d1b
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_bc26fe69d64e9fcd
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_e7b800151f349b69
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10,
      50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11,
      56, 49, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg7 from 32 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
