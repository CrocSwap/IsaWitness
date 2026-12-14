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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTP_TVAL_EL0_SysRegRead_aa86b862886b57ac
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8,
      10, 5, 8, 10, 5, 8, 11, 10, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49,
      7, 11, 49, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8,
      6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10,
      5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8, 6, 11, 49, 7, 11, 10, 10, 5, 7, 9, 10, 7,
      9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49,
      10, 10, 49, 8, 6, 11, 10, 5, 7, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 11, 10, 50,
      49, 10, 5, 10, 66, 10, 5, 7, 49, 10, 10, 49, 8, 6, 10, 7, 10, 7, 11, 10, 5, 10, 5, 7, 7,
      11, 10, 49, 9, 10, 7, 9, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 10, 5, 49, 11, 10,
      50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 7, 9, 10, 7,
      9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6,
      10, 7, 7, 11, 10, 49, 9, 10, 7, 9, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 10, 5, 49,
      11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 11, 10, 10, 5, 10, 7, 8, 6, 11, 49, 7, 11, 10,
      10, 5, 7, 9, 10, 7, 9, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 10, 10, 5, 10, 7,
      11, 10, 5, 7, 7, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 11, 10, 50, 49, 10, 5,
      10, 66, 10, 5, 7, 49, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTVCT_EL0_SysRegRead_1d562372e622baf9
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 10, 49, 11, 10,
      5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10,
      5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7,
      9, 11, 49, 10, 10, 50, 11, 10, 49, 10, 7, 11, 7, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 5, 7,
      10, 5, 49, 10, 66, 10, 5, 7, 49, 11, 10, 10, 49, 7, 11, 49, 10, 50, 11, 10, 66, 10, 5, 7,
      10, 5, 49, 10, 66, 10, 5, 7, 49, 11, 11, 10, 66, 10, 5, 7, 10, 5, 49, 10, 66, 10, 5, 7, 49,
      11, 10, 10, 50, 11, 10, 50, 7, 7, 11, 10, 66, 10, 5, 7, 10, 5, 49, 10, 10, 50, 11, 50, 7,
      11, 10, 66, 10, 5, 7, 10, 66, 10, 5, 10, 5, 8, 7, 49, 10, 66, 10, 5, 7, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CONTEXTIDR_EL2_SysRegRead_0a5ce1fa99f54107
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 10,
      10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11,
      49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10,
      57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16,
      50, 49, 10, 5, 49, 11, 11, 10, 5, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CONTEXTIDR_EL2_SysRegRead_dc0e6b987e373678
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49,
      7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ELR_EL2_SysRegRead_98b7799847de6b3f
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 10, 5, 49, 10,
      10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ELR_EL2_SysRegRead_cdeb265f6e920d74
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 49, 10,
      10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10,
      5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49,
      10, 5, 49, 11, 11, 10, 5, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ESR_EL1_SysRegRead_00d45479b3791ebf
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 10,
      10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11,
      49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10,
      57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16,
      50, 49, 10, 5, 49, 11, 11, 10, 5, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ESR_EL1_SysRegRead_0503f2c5949dd1a4
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 10, 5, 49, 10,
      10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg0 from 8 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
