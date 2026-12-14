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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MPAMVPM1_EL2_SysRegWrite_b3375ea335a1385f
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 49, 66, 10, 57, 8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56,
      49, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MPAMVPM2_EL2_SysRegWrite_8d820331d39fc415
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 49, 66, 10, 57, 8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56,
      49, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MPAMVPM3_EL2_SysRegWrite_021494dfdc0c0bfb
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 49, 66, 10, 57, 8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56,
      49, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MPAMVPM4_EL2_SysRegWrite_b24395e23de9de27
    , #[10, 5, 8, 10, 5, 8, 10, 66, 10, 5, 10, 5, 8, 7, 8, 10, 50, 8, 11, 56, 11, 10, 10, 49, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 49, 66, 10, 57, 8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10,
      50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 49, 56, 11, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56,
      49, 10, 49, 5, 11, 10, 49, 5, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5 from 68 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
