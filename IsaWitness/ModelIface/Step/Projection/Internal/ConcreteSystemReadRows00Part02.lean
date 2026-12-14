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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ESR_EL1_SysRegRead_a03e2d9d46c81b7f
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11,
      10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8,
      10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 5,
      49, 56, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 5, 49, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.FPSR_SysRegRead_f0c8f9b942affbc0
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10,
      49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 10, 7, 7, 11, 49,
      10, 10, 49, 10, 7, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 11, 49, 10, 10, 49, 10, 7, 7, 11, 49, 10, 10, 49, 10, 7, 7, 11, 49, 10, 10, 50, 7, 11,
      10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7,
      9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 11, 49, 10, 10, 50, 7, 11, 10, 10,
      50, 7, 11, 56, 49, 10, 5, 49, 11, 11, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.HAFGRTR_EL2_SysRegRead_b9d391a626b7035e
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7,
      11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8,
      8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10, 10,
      50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.HCR_EL2_SysRegRead_5224f361c75e16cb
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57,
      8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11,
      10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.HDFGRTR_EL2_SysRegRead_2c14bf21b897a1bb
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7,
      11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8,
      8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10, 10,
      50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.HSTR_EL2_SysRegRead_4e780f9f195cb950
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57,
      8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11,
      10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_AP0R_EL1_SysRegRead_4af9bde7d3ab9efe
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_AP0R_EL1_SysRegRead_51434e4b9d244793
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 56])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg0 from 16 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
