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
    IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf.ArmFull.Functions.TTBR1_EL2_SysRegRead128_712360e50061655a
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 10, 57, 44, 44, 10, 49, 49, 11, 10, 5,
      10, 57, 44, 44, 10, 49, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf.ArmFull.Functions.TTBR1_EL2_SysRegRead128_ae708511fcb38e92
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 49, 7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9,
      11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 49,
      11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10,
      50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 10, 57, 44, 44, 10, 49, 49, 10, 50,
      10, 57, 44, 44, 10, 49, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7,
      9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 11, 10,
      5, 10, 57, 44, 44, 10, 49, 49, 10, 50, 10, 57, 44, 44, 10, 49, 49, 11, 10, 50, 10, 57, 44,
      44, 10, 49, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf.ArmFull.Functions.VTTBR_EL2_SysRegRead128_a9b3226c12a0e07e
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7,
      11, 10, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11,
      10, 5, 7, 7, 8, 7, 16, 50, 10, 57, 44, 44, 10, 49, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 10, 57, 44, 44, 10, 49, 49, 11, 10,
      50, 10, 57, 44, 44, 10, 49, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead128 from 8 take 3
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemRead128Scope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf
  excluding []
  by system_read128_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead128
