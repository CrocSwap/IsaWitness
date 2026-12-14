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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 10, 66, 8, 8, 10, 10, 5, 10, 7, 8, 6, 8, 6, 11, 7, 10, 5, 10, 7, 8,
      6, 11, 10, 5, 7, 7, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 10, 7, 9,
      10, 10, 5, 7, 9, 8, 7, 49, 11, 10, 5, 10, 66, 8, 8, 10, 10, 5, 10, 7, 8, 6, 8, 6, 11, 7,
      10, 5, 10, 7, 8, 6, 11, 10, 5, 7, 7, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 7, 9, 10, 7,
      9, 11, 10, 7, 9, 10, 10, 5, 7, 9, 8, 7, 49, 11, 10, 5, 10, 66, 8, 8, 10, 10, 5, 10, 7, 8,
      6, 8, 6, 11, 7, 10, 5, 10, 7, 8, 6, 11, 10, 5, 7, 7, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10,
      5, 7, 9, 10, 7, 9, 11, 10, 7, 9, 10, 10, 5, 7, 9, 8, 7, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 7, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 49, 11, 10, 10, 49, 7, 11, 49, 49, 56, 11, 10, 10,
      49, 8, 6, 7, 11, 10, 10, 49, 8, 6, 11, 7, 2, 7, 11, 10, 7, 9, 10, 10, 5, 7, 9, 9, 10, 7, 9,
      11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.MDCCSR_EL0_SysRegRead_01ce581683168bc2
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 10, 50, 11, 50, 7, 11,
      10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9,
      10, 7, 9, 11, 56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50,
      9, 10, 7, 9, 11, 56, 11, 10, 10, 49, 11, 10, 5, 7, 7, 11, 49, 49, 10, 10, 49, 7, 11, 49,
      10, 10, 49, 11, 10, 5, 10, 7, 11, 7, 10, 5, 10, 5, 7, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10,
      50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 49, 7, 11, 49, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10,
      50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10,
      5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.PMEVCNTSVR_EL1_SysRegRead_0219fbdb2658ca68
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11,
      10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.PMEVCNTSVR_EL1_SysRegRead_10cfea5393e5a113
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11,
      10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.PMEVCNTSVR_EL1_SysRegRead_36f90261f51de7a4
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11,
      10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg1 from 32 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
