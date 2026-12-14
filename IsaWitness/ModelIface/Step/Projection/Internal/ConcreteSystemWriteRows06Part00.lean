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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e
    , #[10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7, 7, 11, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21
    , #[10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7, 7, 11, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a
    , #[10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7, 7, 11, 10, 49, 5, 56]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e
    , #[10, 5, 10, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7, 7, 11, 10, 49, 5, 56])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6 from 0 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding []
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
