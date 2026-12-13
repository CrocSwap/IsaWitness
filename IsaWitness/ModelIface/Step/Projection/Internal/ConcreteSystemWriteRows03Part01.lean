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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHCTL_EL2_SysRegWrite_c57f8627acf05dc2
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 49, 5, 11, 11, 10, 49, 5, 10, 49, 5, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHCTL_EL2_SysRegWrite_ee82b0f294f84a10
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 49, 5, 11, 10, 49, 5,
      7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHPS_CVAL_EL2_SysRegWrite_b8b5a6dbe1e48dd1
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 10, 49, 7, 11,
      49, 56, 11, 10, 66, 10, 50, 7, 11, 56, 10, 49, 5, 11, 11, 56, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.CNTHP_TVAL_EL2_SysRegWrite_7488d8357bdbd8b8
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 49, 10, 66, 10, 5, 7,
      5, 11, 10, 49, 10, 66, 10, 5, 7, 5, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg3 from 4 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
