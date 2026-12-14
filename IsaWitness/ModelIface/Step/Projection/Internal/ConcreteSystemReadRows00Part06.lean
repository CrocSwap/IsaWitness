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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICV_BPR1_EL1_SysRegRead_3b949083543338aa
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6,
      10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10,
      49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49,
      10, 50, 11, 11, 10, 5, 49, 10, 5, 49, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7,
      11, 5, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50,
      9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 11, 11,
      10, 5, 49, 10, 5, 49, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 49,
      11, 11, 49, 11, 10, 5, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICV_NMIAR1_EL1_SysRegRead_fc1b7cc86475bbcb
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50,
      7, 7, 11, 5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11,
      11, 56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7,
      9, 11, 56, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 50, 7, 11,
      10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 11, 56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10,
      2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50,
      7, 11, 56, 49, 10, 5, 49, 11, 11, 56, 11, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 8, 6, 7, 11, 10, 10, 49, 8, 6, 11, 7, 2, 7, 11, 10, 7, 9, 10, 10, 5, 7, 9, 9, 10, 7, 9,
      11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_ISAR2_EL1_SysRegRead_b7383eed8683183b
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg0 from 48 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding [
    ArmFull.Functions.ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21]
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
