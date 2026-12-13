/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAddrTranslateCore4
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemDataCacheCore0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemGcsSpecialCore0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemMemZeroAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrTactics

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteSystemInstr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#replay_table system_instr [
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_ALLE1_SysOpsWrite_23dd50d9423d8d4d
    , #[10, 5, 8, 10, 5, 8, 10, 49, 11, 56, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 50,
      66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50,
      10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10,
      54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 10, 52, 8, 7, 11, 10, 50, 66, 10, 10, 5, 10, 7, 11, 7, 10,
      5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66,
      59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8,
      8, 10, 52, 8, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_ALLE1_SysOpsWrite_b217b426d8c641ae
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 50, 66, 10, 10, 5, 10,
      7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10,
      54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8,
      8, 8, 8, 8, 8, 10, 52, 8, 7, 11, 10, 50, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10,
      10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10,
      50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 10, 52, 8, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_ALLE2IS_SysOpsWrite_710719471e64d3ba
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 11, 10, 50, 66,
      10, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10,
      50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54,
      10, 54, 7, 8, 8, 8, 8, 8, 8, 10, 52, 8, 7, 10, 50, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 7,
      10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10,
      66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 10,
      52, 8, 7, 11, 10, 49, 11, 56, 11, 10, 50, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58,
      10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59,
      10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 10, 52, 8, 7,
      10, 50, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54,
      10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10,
      54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 10, 52, 8, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_ALLE2IS_SysOpsWrite_8a96112ff6953240
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 49, 11, 56, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11,
      11, 10, 50, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10,
      54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54,
      10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 10, 52, 8, 7, 10, 50, 66, 10, 10, 5, 10, 7,
      11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10,
      54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8,
      8, 8, 8, 8, 8, 10, 52, 8, 7, 11, 10, 49, 11, 56, 11, 10, 50, 66, 10, 10, 5, 10, 7, 11, 7,
      10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10,
      66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8,
      8, 8, 10, 52, 8, 7, 10, 50, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66,
      10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54,
      10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 10, 52, 8, 7, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysOpsWrite from 64 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf
  excluding []
  by system_instr_replay

end
end IsaWitness.Std.UserView.ConcreteSystemInstr
