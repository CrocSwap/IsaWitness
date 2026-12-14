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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11,
      10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11,
      56, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49,
      9, 10, 7, 9, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 49, 5, 10, 10, 50, 7,
      11, 10, 10, 50, 7, 11, 56, 49, 10, 50, 11, 11, 10, 49, 5, 10, 49, 5, 10, 49, 66, 8, 10, 10,
      50, 11, 10, 50, 7, 7, 11, 5, 5, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 7, 11, 10, 2, 7, 9, 10,
      7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11, 49, 10, 10, 50, 7, 11, 10, 10, 50, 7, 11, 56,
      49, 10, 50, 11, 11, 10, 49, 5, 10, 49, 5, 10, 49, 66, 8, 10, 10, 50, 11, 10, 50, 7, 7, 11,
      5, 5, 11, 11, 49, 11, 10, 49, 5, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e
    , #[10, 5, 8, 10, 50, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 8,
      10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8,
      6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11,
      49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 10, 49, 5, 10, 10, 49, 7, 11, 10, 49, 5, 10,
      10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 11, 10, 10, 50,
      8, 6, 10, 7, 8, 6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7,
      9, 11, 56, 11, 49, 10, 10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10,
      49, 5, 11, 11, 49, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c
    , #[10, 5, 8, 10, 50, 8, 10, 66, 10, 10, 53, 54, 10, 10, 50, 11, 10, 50, 7, 7, 11, 5, 5, 8,
      10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8, 6, 10, 7, 8,
      6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 11,
      49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 49, 7, 11, 49, 10, 10, 50, 11,
      10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 11, 10, 10, 50, 8, 6, 10, 7,
      8, 6, 11, 10, 5, 10, 5, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56,
      11, 49, 10, 10, 50, 11, 10, 5, 10, 5, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 49, 5, 11,
      11, 49, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_20248cc458e10785
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 56])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0 from 32 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
