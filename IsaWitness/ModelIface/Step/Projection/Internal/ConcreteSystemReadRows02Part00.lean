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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ACTLR_EL1_SysRegRead_cc5a0755f0205a72
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 10, 10, 49, 11, 10, 5, 10, 5, 7,
      7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8,
      8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5,
      49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTHP_CVAL_EL2_SysRegRead_5a841847b0720163
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49,
      7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTHP_CVAL_EL2_SysRegRead_ed1c928371f03392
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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10,
      10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8,
      6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10,
      5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8, 6, 11, 49, 7, 11, 10, 10, 5, 7, 9, 10, 7,
      9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49,
      10, 10, 49, 8, 6, 11, 10, 5, 7, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 11, 10, 50,
      49, 10, 5, 10, 66, 10, 5, 7, 49, 10, 10, 50, 11, 10, 49, 10, 7, 11, 7, 10, 5, 10, 5, 7, 7,
      11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 10, 5, 49, 11, 10, 50, 49, 10, 5, 10, 66, 10,
      5, 7, 49, 11, 10, 10, 49, 7, 11, 49, 10, 50, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7,
      10, 5, 49, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 11, 10, 10, 5, 10, 7, 8, 6, 11, 49,
      7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 10, 10,
      5, 10, 7, 11, 10, 5, 7, 7, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 10, 5, 11, 11,
      10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 10, 5, 49, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7,
      49, 11, 11, 10, 50, 49, 10, 10, 50, 11, 10, 50, 7, 7, 11, 10, 5, 10, 66, 10, 5, 7, 10, 5,
      49, 10, 10, 50, 11, 50, 7, 11, 10, 5, 10, 66, 10, 5, 7, 10, 66, 10, 5, 10, 5, 8, 7, 49, 10,
      5, 10, 66, 10, 5, 7, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegRead_42829873ebd7042d
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 50, 49,
      10, 5, 10, 66, 10, 5, 7, 49, 11, 11, 10, 50, 49, 10, 5, 10, 66, 10, 5, 7, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTP_CTL_EL0_SysRegRead_15357e2547a6f65f
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5,
      7, 7, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 66, 10,
      57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50,
      11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 5, 49, 56, 11,
      10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 5, 49, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CNTVOFF_EL2_SysRegRead_f84a995c7f5f427c
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57,
      8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11,
      10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.CONTEXTIDR_EL1_SysRegRead_c6da578db1984530
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11,
      10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8,
      10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 5,
      49, 56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 5, 49, 56, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg2 from 0 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
