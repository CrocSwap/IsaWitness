/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#replay_table system_write [
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9,
      11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 7,
      11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 10, 5, 10, 49, 7, 11, 10, 10,
      50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 49, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10,
      49, 8, 6, 7, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 50, 7, 11, 10,
      10, 50, 7, 11, 56, 49, 10, 5, 10, 5, 10, 49, 7, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11,
      10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 10, 5, 10, 49, 7, 11, 10, 5, 10, 5, 10, 49, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9,
      11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8,
      6, 7, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 7,
      11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 5, 10, 5, 10, 49, 7, 11, 10, 10,
      50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 49, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10,
      49, 8, 6, 7, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 50, 7, 11, 10,
      10, 50, 7, 11, 56, 49, 10, 5, 10, 5, 10, 49, 7, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11,
      10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7,
      11, 56, 49, 10, 5, 10, 5, 10, 49, 7, 11, 10, 5, 10, 5, 10, 49, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.TPIDR_EL1_SysRegWrite_be51f1ab4eeaabd3
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10,
      7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 49, 5, 11, 10, 49, 5, 11, 10, 49,
      5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.TTBR0_EL3_SysRegWrite_3f52a3edf2b13467
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 10, 49, 5, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg1 from 88 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
