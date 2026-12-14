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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b
    , #[10, 66, 10, 57, 10, 5, 7, 11, 56, 10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7, 7,
      11, 10, 5, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a
    , #[10, 66, 10, 57, 10, 5, 7, 11, 56, 10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7, 7,
      11, 10, 5, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e
    , #[10, 5, 8, 10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 56])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg5 from 16 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
