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
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_PAALLOS_SysOpsWrite_b02935bd045e4472
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 66, 10, 10, 50, 11, 10, 5, 7, 7, 10, 58, 10, 10,
      53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50,
      10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 10, 52, 8, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_PAALL_SysOpsWrite_30c81768c02bd90b
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 66, 10, 10, 50, 11, 10, 5, 7, 7, 10, 58, 10, 10,
      53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50,
      10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 10, 52, 8, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_RIPAS2E1IS_SysOpsWrite_7f8b016dbe13814c
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 50, 10, 50, 10, 49,
      66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66,
      59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54,
      10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 53,
      54, 10, 66, 8, 8, 8, 8, 8, 8, 8, 11, 7, 10, 44, 66, 15, 67, 43, 43, 10, 66, 10, 50, 11, 7,
      44, 10, 5, 7, 8, 7, 15, 67, 43, 43, 10, 66, 10, 50, 11, 7, 44, 10, 5, 7, 8, 7, 15, 67, 43,
      43, 7, 6, 10, 50, 7, 44, 44, 8, 8, 8, 8, 7, 44, 44, 8, 8, 8, 8, 11, 7, 10, 44, 44, 8, 7,
      44, 10, 50, 7, 44, 8, 7, 44, 8, 7, 10, 52, 7, 11, 10, 49, 11, 7, 10, 50, 10, 50, 10, 49,
      66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53, 66, 10, 66,
      59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10, 54, 10, 54,
      10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 53,
      54, 10, 66, 8, 8, 8, 8, 8, 8, 8, 11, 7, 10, 44, 66, 15, 67, 43, 43, 10, 66, 10, 50, 11, 7,
      44, 10, 5, 7, 8, 7, 15, 67, 43, 43, 10, 66, 10, 50, 11, 7, 44, 10, 5, 7, 8, 7, 15, 67, 43,
      43, 7, 6, 10, 50, 7, 44, 44, 8, 8, 8, 8, 7, 44, 44, 8, 8, 8, 8, 11, 7, 10, 44, 44, 8, 7,
      44, 10, 50, 7, 44, 8, 7, 44, 8, 7, 10, 52, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_RIPAS2E1IS_SysOpsWrite_f517d8205e0bc7df
    , #[10, 5, 8, 10, 5, 8, 10, 49, 11, 56, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 50,
      10, 50, 10, 49, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10,
      53, 66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50,
      10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
      8, 10, 10, 53, 54, 10, 66, 8, 8, 8, 8, 8, 8, 8, 11, 7, 10, 44, 66, 15, 67, 43, 43, 10, 66,
      10, 50, 11, 7, 44, 10, 5, 7, 8, 7, 15, 67, 43, 43, 10, 66, 10, 50, 11, 7, 44, 10, 5, 7, 8,
      7, 15, 67, 43, 43, 7, 6, 10, 50, 7, 44, 44, 8, 8, 8, 8, 7, 44, 44, 8, 8, 8, 8, 11, 7, 10,
      44, 44, 8, 7, 44, 10, 50, 7, 44, 8, 7, 44, 8, 7, 10, 52, 7, 11, 10, 49, 11, 7, 10, 50, 10,
      50, 10, 49, 66, 10, 10, 5, 10, 7, 11, 7, 10, 5, 10, 7, 11, 7, 10, 5, 7, 10, 58, 10, 10, 53,
      66, 10, 66, 59, 10, 54, 10, 50, 10, 50, 10, 54, 10, 54, 10, 66, 59, 10, 66, 59, 10, 50, 10,
      54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
      10, 10, 53, 54, 10, 66, 8, 8, 8, 8, 8, 8, 8, 11, 7, 10, 44, 66, 15, 67, 43, 43, 10, 66, 10,
      50, 11, 7, 44, 10, 5, 7, 8, 7, 15, 67, 43, 43, 10, 66, 10, 50, 11, 7, 44, 10, 5, 7, 8, 7,
      15, 67, 43, 43, 7, 6, 10, 50, 7, 44, 44, 8, 8, 8, 8, 7, 44, 44, 8, 8, 8, 8, 11, 7, 10, 44,
      44, 8, 7, 44, 10, 50, 7, 44, 8, 7, 44, 8, 7, 10, 52, 7, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysOpsWrite from 96 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf
  excluding []
  by system_instr_replay

end
end IsaWitness.Std.UserView.ConcreteSystemInstr
