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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MDRAR_EL1_SysRegRead_9bbd6b527037e7d1
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2,
      7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11,
      49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10,
      10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MDSCR_EL1_SysRegRead_cf631f2b4ddd25e0
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49,
      11, 10, 5, 10, 5, 7, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 49,
      11, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66,
      10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 5, 49, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MECIDR_EL2_SysRegRead_22d6791638dc141a
    , #[10, 5, 8, 11, 56, 11, 56, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MECID_A0_EL2_SysRegRead_d1ae9fcf467da39c
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MECID_P0_EL2_SysRegRead_63d80c0de4f28c1a
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MVFR1_EL1_SysRegRead_ac66b9abd61faeb2
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.NZCV_SysRegRead_66dd3f91dc048279
    , #[10, 5, 8, 11, 10, 5, 10, 5, 10, 5, 10, 5, 49, 11, 10, 5, 10, 5, 10, 5, 10, 5, 49, 11, 10,
      5, 10, 5, 10, 5, 10, 5, 49, 11, 10, 5, 10, 5, 10, 5, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.OSDTRRX_EL1_SysRegRead_ed7388c985c3d430
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 10, 10, 50, 11, 50, 7, 11, 10,
      5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10,
      7, 9, 11, 56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9,
      10, 7, 9, 11, 56, 10, 10, 49, 7, 11, 49, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 49, 10,
      10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10,
      5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10,
      7, 9, 11, 56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9,
      10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10,
      50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg3 from 40 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
