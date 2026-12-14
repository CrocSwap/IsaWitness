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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_PFR0_EL1_SysRegRead_51a48b3c62008265
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.IFSR32_EL2_SysRegRead_bc5173df6fb29c65
    , #[10, 5, 8, 10, 5, 8, 10, 50, 11, 56, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49,
      11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ISR_EL1_SysRegRead_9452dc797f0bae53
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10,
      7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5,
      49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MAIR2_EL2_SysRegRead_64c24db4df3eb258
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 49, 7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9,
      11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 49,
      11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10,
      66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 5, 49,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 11, 10, 5, 49, 10, 5, 49, 11, 10, 5,
      49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MAIR2_EL2_SysRegRead_88d9ce00117fb633
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MAIR_EL3_SysRegRead_3a3602f6f0c9e03f
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg3 from 32 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
