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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ACCDATA_EL1_SysRegRead_6deec7bc548bcc31
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 50,
      7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10,
      2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11,
      56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ACTLR_EL2_SysRegRead_949275ba7f389456
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49,
      7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.AIDR_EL1_SysRegRead_3367279f59657745
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49,
      49, 56, 11, 10, 10, 49, 7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9,
      10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ALLINT_SysRegRead_ee53c92ec04c7280
    , #[10, 5, 8, 11, 56, 11, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.APIBKeyHi_EL1_SysRegRead_8d14ffa361259fa2
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8,
      6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49,
      7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9,
      10, 7, 9, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegRead_79f3fb88a16d36e6
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 10, 49, 11, 10,
      5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10,
      5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11,
      49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8,
      6, 11, 49, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 10,
      5, 49, 10, 10, 49, 8, 6, 11, 10, 5, 7, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 10, 5,
      49, 10, 5, 49, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49,
      8, 6, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7,
      11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8,
      8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 5, 49, 11, 10, 10, 5, 10, 7, 8, 6,
      11, 49, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 10, 5, 49, 10, 10, 5, 10, 7, 11, 10, 5, 7, 7,
      11, 10, 5, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegRead_9ed12a041f4d5569
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10, 49, 7, 11,
      49, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 5, 49, 11, 11, 56, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTP_TVAL_EL0_SysRegRead_65dd187dcad1babf
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 11,
      11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 50,
      7, 9, 10, 7, 9, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 56, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg0 from 0 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
