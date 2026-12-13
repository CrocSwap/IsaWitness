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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CLIDR_EL1_SysRegRead_e5c2643fd321419d
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49,
      7, 11, 49, 49, 56, 11, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 5, 49,
      11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTHPS_TVAL_EL2_SysRegRead_893c5b3a9908faeb
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10,
      49, 7, 11, 49, 56, 11, 10, 66, 10, 50, 7, 11, 56, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7,
      49, 11, 11, 56, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTKCTL_EL1_SysRegRead_dfa3587117fd7e6d
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 5, 49,
      56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 5, 49, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTP_CVAL_EL0_SysRegRead_ea3c2820c47244b3
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5,
      7, 7, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 66, 10,
      57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50,
      11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 5, 49, 56, 11,
      10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 5, 49, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTV_CVAL_EL0_SysRegRead_e31d635daf585919
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5,
      7, 7, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 66, 10,
      57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50,
      11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 5, 49, 56, 11,
      10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 5, 49, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CPTR_EL2_SysRegRead_70f3036b7ed095c4
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.DBGAUTHSTATUS_EL1_SysRegRead_d85001e86a493d96
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49,
      11, 10, 5, 10, 5, 7, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg5 from 8 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding [
    ArmFull.Functions.CNTPCT_EL0_SysRegRead_30a0e264d583fe56]
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
