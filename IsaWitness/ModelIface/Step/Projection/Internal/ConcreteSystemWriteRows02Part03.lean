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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 10, 49, 11, 10,
      5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10,
      5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11,
      49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8,
      6, 11, 49, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 10,
      49, 5, 10, 10, 49, 8, 6, 11, 10, 5, 7, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 10, 49,
      5, 10, 49, 5, 11, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49,
      8, 6, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 11, 10, 5, 10, 5, 10, 5, 7, 7,
      11, 10, 49, 66, 10, 57, 8, 66, 10, 57, 10, 57, 10, 5, 8, 10, 66, 10, 50, 8, 10, 50, 8, 8,
      8, 10, 10, 50, 11, 10, 5, 7, 7, 8, 7, 50, 10, 49, 5, 11, 10, 10, 5, 10, 7, 8, 6, 11, 49, 7,
      11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 10, 49, 5, 10, 10, 5, 10, 7, 11, 10, 5, 7, 7, 11, 10,
      49, 5, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHVS_CVAL_EL2_SysRegWrite_5acd4d20ee782a13
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10, 49, 7, 11,
      49, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 49, 5, 11, 11, 56, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegWrite_6e74ff633c511335
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 49, 10, 66, 10, 5, 7,
      5, 11, 10, 49, 10, 66, 10, 5, 7, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 10, 49, 11, 10, 5, 10, 5,
      7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5,
      7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49,
      10, 10, 49, 8, 6, 8, 6, 11, 49, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7,
      9, 10, 7, 9, 11, 10, 49, 10, 66, 10, 5, 7, 5, 10, 10, 49, 8, 6, 11, 10, 5, 7, 7, 11, 10,
      10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 10, 49, 10, 66, 10, 5, 7, 5, 10, 10, 50, 11, 10, 49, 10,
      7, 11, 7, 10, 5, 10, 5, 7, 7, 11, 10, 49, 10, 66, 10, 5, 7, 10, 5, 5, 10, 49, 10, 66, 10,
      5, 7, 5, 11, 10, 10, 49, 7, 11, 49, 10, 50, 11, 10, 49, 10, 66, 10, 5, 7, 10, 5, 5, 10, 49,
      10, 66, 10, 5, 7, 5, 11, 10, 10, 5, 10, 7, 8, 6, 11, 49, 7, 11, 10, 10, 5, 7, 9, 10, 7, 9,
      11, 10, 49, 10, 66, 10, 5, 7, 5, 10, 10, 5, 10, 7, 11, 10, 5, 7, 7, 11, 10, 49, 10, 66, 10,
      5, 7, 5, 10, 5, 11, 10, 49, 10, 66, 10, 5, 7, 10, 5, 5, 10, 49, 10, 66, 10, 5, 7, 5, 11,
      10, 10, 50, 11, 10, 50, 7, 7, 11, 10, 49, 10, 66, 10, 5, 7, 10, 5, 5, 10, 10, 50, 11, 50,
      7, 11, 10, 49, 10, 66, 10, 5, 7, 10, 66, 10, 5, 10, 5, 8, 7, 5, 10, 49, 10, 66, 10, 5, 7,
      5, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg2 from 12 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
