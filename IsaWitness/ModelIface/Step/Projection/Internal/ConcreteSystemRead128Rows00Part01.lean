/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemRead128Tactics

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteSystemRead128
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#replay_table system_read128 [
  (
    IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf.ArmFull.Functions.TTBR0_EL1_SysRegRead128_e74a87d5451e7769
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 49, 7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10,
      7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 11, 10, 50, 10, 7, 7, 7, 11, 49, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10,
      66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7,
      7, 8, 7, 16, 50, 10, 57, 44, 44, 10, 49, 49, 10, 50, 10, 57, 44, 44, 10, 49, 49, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 11, 10, 50, 10, 57, 44, 44, 10, 49, 49, 10,
      50, 10, 57, 44, 44, 10, 49, 49, 11, 10, 50, 10, 57, 44, 44, 10, 49, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf.ArmFull.Functions.TTBR0_EL1_SysRegRead128_ef7a13f49fb9674d
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8,
      10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 10, 57, 44, 44, 10, 49, 49, 10, 10, 49, 7, 11,
      49, 56, 11, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9,
      10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 10, 57, 44, 44, 10,
      49, 49, 56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 50, 10, 57,
      44, 44, 10, 49, 49, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf.ArmFull.Functions.TTBR0_EL2_SysRegRead128_05dc18b820cc86b7
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 10, 57, 44, 44, 10, 49, 49, 11, 10,
      50, 10, 57, 44, 44, 10, 49, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf.ArmFull.Functions.TTBR1_EL1_SysRegRead128_16388106e031d578
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8,
      10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 10, 57, 44, 44, 10, 49, 49, 10, 10, 49, 7, 11,
      49, 56, 11, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9,
      10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 10, 57, 44, 44, 10,
      49, 49, 56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 50, 10, 57,
      44, 44, 10, 49, 49, 56, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead128 from 4 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemRead128Scope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf
  excluding []
  by system_read128_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead128
