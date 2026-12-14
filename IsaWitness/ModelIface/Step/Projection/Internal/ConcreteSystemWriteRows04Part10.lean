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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MDCR_EL2_SysRegWrite_b68bb751a2e2a82d
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MDSELR_EL1_SysRegWrite_96ef452973a846b6
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8,
      6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      49, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8,
      6, 7, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 10, 49, 11, 10, 5, 10, 5, 7, 7, 11, 49, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49,
      66, 8, 10, 5, 10, 5, 10, 5, 10, 5, 10, 10, 5, 10, 7, 11, 10, 5, 7, 7, 11, 10, 5, 5, 7, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11,
      56, 49, 10, 49, 66, 8, 10, 5, 10, 5, 10, 5, 10, 5, 10, 10, 5, 10, 7, 11, 10, 5, 7, 7, 11,
      10, 5, 5, 7, 11, 10, 49, 66, 8, 10, 5, 10, 5, 10, 5, 10, 5, 10, 10, 5, 10, 7, 11, 10, 5, 7,
      7, 11, 10, 5, 5, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MECID_A1_EL2_SysRegWrite_bc98456a1287bbce
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.MECID_P1_EL2_SysRegWrite_3807276157365bf3
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 11, 56, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10,
      50, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 11, 10, 49, 5, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4 from 40 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
