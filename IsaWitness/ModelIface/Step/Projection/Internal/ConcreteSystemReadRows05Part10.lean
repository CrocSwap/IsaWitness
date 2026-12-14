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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SPMINTENSET_EL1_SysRegRead_93608e9ab6758704
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 8, 6, 8,
      6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 50, 8, 6, 8, 6, 8, 6, 11, 10, 66, 10, 5, 8, 10, 5, 7, 7, 7, 11, 10, 2, 7,
      9, 10, 7, 9, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49,
      8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6,
      7, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 11, 10, 66, 10, 5,
      8, 10, 5, 7, 7, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 11, 10, 50, 7, 7, 11, 56, 49, 10,
      10, 50, 11, 10, 66, 10, 5, 8, 10, 5, 7, 7, 7, 11, 10, 10, 50, 11, 10, 50, 7, 7, 11, 56, 49,
      10, 5, 49, 11, 10, 10, 50, 8, 6, 8, 6, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 10, 50,
      7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 8, 6, 8, 6, 8, 6, 11, 10, 66,
      10, 5, 8, 10, 5, 7, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11,
      10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 11, 10, 50, 7, 7, 11, 56, 49,
      10, 10, 50, 11, 10, 66, 10, 5, 8, 10, 5, 7, 7, 7, 11, 10, 10, 50, 11, 10, 50, 7, 7, 11, 56,
      49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SPMSELR_EL0_SysRegRead_423f70f41ec02ca1
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9,
      11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 7,
      11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10,
      7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 8, 6,
      8, 6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11,
      10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11,
      56, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10,
      50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10,
      5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SPSR_EL3_SysRegRead_df09fc431da6e372
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SP_EL0_SysRegRead_83d763503fa7e549
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 11, 56, 10, 5, 49, 11, 11, 56, 10, 5, 49, 11, 11, 56, 10,
      5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SP_EL1_SysRegRead_424b458c54382730
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57,
      8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11,
      10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TPIDR2_EL0_SysRegRead_71cf61d7c1b2b93d
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10,
      49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8, 6, 8, 6, 7,
      11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9,
      10, 7, 9, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6,
      7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10,
      50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TPIDRRO_EL0_SysRegRead_914a0b925fac624e
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 49, 8, 6, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7,
      7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10,
      5, 49, 11, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9,
      10, 7, 9, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TPIDR_EL0_SysRegRead_512297cd575d98fa
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 49, 8, 6, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7,
      7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10,
      5, 49, 11, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9,
      10, 7, 9, 11, 49, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg5 from 80 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
