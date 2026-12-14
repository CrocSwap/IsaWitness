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
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.POR_EL3_SysRegWrite_09c8bd91786b4cc2
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 10, 49, 5, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6
    , #[10, 10, 5, 10, 7, 11, 66, 10, 66, 10, 50, 11, 7, 10, 50, 8, 7, 7, 7, 11, 10, 49, 5, 56])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0 from 72 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf
  excluding [
    ArmFull.Functions.SCTLR_EL1_SysRegWrite_1f16cf8f72a09413,
    ArmFull.Functions.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8]
  by system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
