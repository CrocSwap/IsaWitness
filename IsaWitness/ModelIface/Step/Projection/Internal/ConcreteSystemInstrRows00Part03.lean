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
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.AT_S1E3W_SysOpsWrite_6d38ab8c7cb15a2d
    , #[10, 5, 8, 11, 56, 11, 56, 11, 56, 11, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.BRB_IALL_SysOpsWrite_dd273770082db6a6
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8,
      6, 10, 7, 8, 6, 10, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 10, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9,
      10, 7, 9, 11, 49, 10, 10, 50, 10, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 10, 7,
      7, 11, 10, 10, 50, 7, 11, 56, 49, 66, 10, 50, 8, 8, 8, 10, 42, 10, 58, 10, 5, 10, 5, 10, 5,
      10, 5, 10, 5, 10, 5, 8, 7, 8, 7, 11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 10, 7, 7, 11, 10, 2, 7,
      9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 10, 7, 7, 11,
      10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 10, 7, 7, 11, 10, 10,
      50, 7, 11, 56, 49, 10, 10, 50, 10, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 66, 10, 50, 8, 8,
      8, 10, 42, 10, 58, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 8, 7, 8, 7, 11, 66, 10, 50, 8,
      8, 8, 10, 42, 10, 58, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 8, 7, 8, 7, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.BRB_INJ_SysOpsWrite_9a0dba3ea5bd7523
    , #[10, 5, 8, 10, 50, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 50, 8,
      6, 10, 7, 8, 6, 10, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9, 11, 56, 10,
      10, 50, 8, 6, 10, 7, 8, 6, 10, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10, 7, 9,
      11, 56, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9,
      10, 7, 9, 11, 49, 10, 10, 50, 10, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50, 10, 7,
      7, 11, 10, 10, 50, 7, 11, 56, 49, 66, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 50, 10, 50, 10, 5, 10, 50, 10, 5, 10, 50, 10, 5, 10, 50, 11, 50, 7,
      11, 10, 10, 50, 8, 6, 10, 7, 8, 6, 10, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10, 50, 9, 10,
      7, 9, 11, 56, 10, 10, 50, 8, 6, 10, 7, 8, 6, 10, 7, 7, 11, 10, 2, 7, 9, 10, 7, 9, 11, 10,
      50, 9, 10, 7, 9, 11, 56, 10, 10, 50, 10, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 10, 10, 50,
      10, 7, 7, 11, 10, 10, 50, 7, 11, 56, 49, 66, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 50, 10, 50, 10, 5, 10, 50, 10, 5, 10, 50, 10, 5, 10, 50, 11,
      50, 7, 11, 66, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      50, 10, 50, 10, 5, 10, 50, 10, 5, 10, 50, 10, 5, 10, 50, 11, 50, 7, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysOpsWrite from 12 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf
  excluding [
    ArmFull.Functions.AT_S1E3R_SysOpsWrite_260837ba334806bd]
  by system_instr_replay

end
end IsaWitness.Std.UserView.ConcreteSystemInstr
