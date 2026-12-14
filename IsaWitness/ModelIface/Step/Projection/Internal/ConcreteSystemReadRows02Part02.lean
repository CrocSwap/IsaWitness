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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_AP1R_EL1_SysRegRead_a0d3f3e1a65fa7f7
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6,
      10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10,
      49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49,
      10, 50, 11, 11, 10, 5, 49, 10, 5, 49, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7,
      11, 10, 57, 10, 5, 8, 7, 10, 57, 10, 5, 8, 7, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11,
      10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10,
      50, 7, 11, 56, 49, 10, 50, 11, 11, 10, 5, 49, 10, 5, 49, 10, 66, 10, 10, 53, 54, 10, 10,
      50, 11, 10, 50, 7, 7, 11, 10, 57, 10, 5, 8, 7, 10, 57, 10, 5, 8, 7, 49, 11, 11, 49, 11, 10,
      5, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_CTLR_EL1_SysRegRead_eb1de12df33d5c37
    , #[10, 5, 8, 10, 50, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 8,
      10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6,
      10, 7, 8, 6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 49, 7, 11, 10,
      5, 49, 10, 10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 11, 11,
      10, 5, 49, 10, 5, 49, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 49,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11,
      10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 50, 11, 11, 10, 5, 49, 10, 5, 49, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11,
      10, 50, 7, 7, 11, 5, 5, 49, 11, 11, 49, 11, 10, 5, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_SRE_EL1_SysRegRead_66e16dcbec736265
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 7, 11, 49,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 11, 11, 10, 5, 49, 10, 5, 49, 10, 66,
      10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8,
      6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10,
      10, 50, 7, 11, 56, 49, 10, 50, 11, 11, 10, 5, 49, 10, 5, 49, 10, 66, 10, 10, 53, 54, 10,
      10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 49, 11, 11, 10, 5, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_59f0de8946000971
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_5c5dde09d918dae7
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7,
      11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8,
      8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 11, 49,
      10, 5, 49, 11, 11, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICH_MISR_EL2_SysRegRead_c4aa5214cb9e1506
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 11,
      49, 10, 5, 49, 11, 11, 49, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg2 from 16 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
