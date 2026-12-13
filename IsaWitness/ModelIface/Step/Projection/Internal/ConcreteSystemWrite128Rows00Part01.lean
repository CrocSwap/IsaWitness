/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWrite128Tactics

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteSystemWrite128
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#replay_table system_write128 [
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite128.Leaf.ArmFull.Functions.TTBR0_EL1_SysRegWrite128_66ee61de597f133e
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 49, 7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10,
      7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 11, 10, 50, 10, 7, 7, 7, 11, 49, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10,
      49, 10, 49, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50,
      11, 10, 5, 7, 7, 8, 7, 50, 10, 50, 10, 49, 10, 49, 66, 8, 10, 50, 10, 66, 8, 10, 10, 50,
      11, 10, 50, 7, 7, 11, 5, 5, 5, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10,
      7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 11,
      10, 50, 10, 49, 10, 49, 66, 8, 10, 5, 10, 5, 5, 10, 50, 10, 49, 10, 49, 66, 8, 10, 50, 10,
      66, 8, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 5, 11, 10, 50, 10, 49, 10, 49, 66, 8, 10,
      50, 10, 66, 8, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite128.Leaf.ArmFull.Functions.TTBR0_EL1_SysRegWrite128_8ea27f288a4b152e
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 10, 5, 7, 7, 11, 10, 49, 10, 49, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10,
      50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 10, 49, 10, 49, 66, 8, 10, 50, 10,
      66, 8, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 5, 56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10,
      50, 7, 9, 10, 7, 9, 11, 10, 50, 10, 49, 10, 49, 66, 8, 10, 50, 10, 66, 8, 10, 10, 50, 11,
      10, 50, 7, 7, 11, 5, 5, 5, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite128.Leaf.ArmFull.Functions.TTBR0_EL2_SysRegWrite128_db720477dd35bd78
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 10, 49, 10, 49, 66, 8, 10, 5, 10, 5,
      5, 11, 10, 50, 10, 49, 10, 49, 66, 8, 10, 5, 10, 5, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite128.Leaf.ArmFull.Functions.TTBR1_EL1_SysRegWrite128_d20c29029eb4ed94
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 10, 5, 7, 7, 11, 10, 49, 10, 49, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10,
      50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 10, 49, 10, 49, 66, 8, 10, 50, 10,
      66, 8, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 5, 56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10,
      50, 7, 9, 10, 7, 9, 11, 10, 50, 10, 49, 10, 49, 66, 8, 10, 50, 10, 66, 8, 10, 10, 50, 11,
      10, 50, 7, 7, 11, 5, 5, 5, 56, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite128 from 4 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWrite128Scope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite128.Leaf
  excluding []
  by system_write128_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite128
