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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_AP0R_EL1_SysRegRead_c5e122be1753fb85
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6,
      7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 49, 7, 11,
      49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 11, 49, 10, 5,
      49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_AP0R_EL1_SysRegRead_c718785136d493b9
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_BPR0_EL1_SysRegRead_b8c7d452ff7b9c66
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6,
      7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 49, 7, 11,
      49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 11, 49, 10, 5,
      49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_HPPIR0_EL1_SysRegRead_03eb902d5ba703ac
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6,
      7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 49, 7, 11,
      49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 11, 49, 10, 5,
      49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_HPPIR1_EL1_SysRegRead_49e183ca83eb8361
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6,
      7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 49, 7, 11,
      49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 11, 49, 10, 5,
      49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_PMR_EL1_SysRegRead_538510958f22076c
    , #[10, 5, 8, 10, 50, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 8,
      10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8,
      6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11,
      49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10,
      10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7,
      9, 11, 56, 11, 49, 10, 10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10,
      5, 49, 11, 11, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICC_RPR_EL1_SysRegRead_ed1234736c835707
    , #[10, 5, 8, 10, 50, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 8,
      10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8,
      6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11,
      49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10, 10, 49, 7, 11, 10, 5, 49, 10,
      10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7,
      9, 11, 56, 11, 49, 10, 10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10,
      5, 49, 11, 11, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.ICH_EISR_EL2_SysRegRead_b94071bbed7793e6
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 11,
      49, 10, 5, 49, 11, 11, 49, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg0 from 24 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
