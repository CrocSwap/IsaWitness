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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SMCR_EL3_SysRegRead_131f4d5255bb9624
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 11, 49, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SPMACCESSR_EL3_SysRegRead_04a853a73f22109c
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.SPMDEVARCH_EL1_SysRegRead_f379f5d64ab8b025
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
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TCO_SysRegRead_fec6636824256193
    , #[10, 5, 8, 11, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TFSRE0_EL1_SysRegRead_e7166fad237839bf
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7,
      11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 7, 11, 49, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11,
      10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TFSR_EL1_SysRegRead_629d1d7950939eef
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8,
      10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 16, 50, 49, 10, 10, 49, 7, 11, 49, 56,
      11, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7,
      9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 49, 56, 11, 10, 10, 49, 8,
      6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 10, 5, 49, 56, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TFSR_EL2_SysRegRead_5ac7c240abc0c535
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 49, 11, 10, 5,
      10, 5, 10, 5, 7, 7, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11,
      56, 49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7, 11, 10, 66, 10, 57, 8, 16, 66, 10, 57,
      10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8, 8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7,
      16, 50, 49, 10, 5, 49, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11,
      10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 11, 10, 5, 49,
      10, 5, 49, 11, 10, 5, 49, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemRead.Leaf.ArmFull.Functions.TFSR_EL2_SysRegRead_c301d170f18e0e34
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 11, 10, 5, 10,
      5, 7, 7, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9,
      10, 7, 9, 11, 56, 10, 10, 49, 7, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10,
      5, 49, 10, 10, 49, 7, 11, 49, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9,
      10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49,
      10, 5, 49, 11, 10, 5, 49, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg6 from 80 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf
  excluding []
  by system_read_replay

end
end IsaWitness.Std.UserView.ConcreteSystemRead
