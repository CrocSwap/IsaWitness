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
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.AT_S12E0R_SysOpsWrite_0c5b1bd4a1d08392
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 10, 5, 10, 5, 10, 7,
      11, 7, 10, 5, 10, 5, 7, 11, 10, 49, 48, 10, 49, 48, 11, 10, 49, 11, 10, 49, 48, 10, 10, 49,
      11, 10, 5, 10, 5, 10, 7, 11, 7, 10, 5, 10, 5, 7, 7, 11, 10, 49, 48, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.AT_S12E0W_SysOpsWrite_ebaedef9bc851c96
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 10, 5, 10, 5, 10, 7,
      11, 7, 10, 5, 10, 5, 7, 11, 10, 49, 48, 10, 49, 48, 11, 10, 49, 11, 10, 49, 48, 10, 10, 49,
      11, 10, 5, 10, 5, 10, 7, 11, 7, 10, 5, 10, 5, 7, 7, 11, 10, 49, 48, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.AT_S12E1R_SysOpsWrite_90c7bc3b4c4e8ad2
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 10, 5, 10, 5, 10, 7,
      11, 7, 10, 5, 10, 5, 7, 11, 10, 49, 48, 10, 49, 48, 11, 10, 49, 11, 10, 49, 48, 10, 10, 49,
      11, 10, 5, 10, 5, 10, 7, 11, 7, 10, 5, 10, 5, 7, 7, 11, 10, 49, 48, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.AT_S12E1W_SysOpsWrite_1152e7884348cb33
    , #[10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 56, 11, 10, 10, 5, 10, 5, 10, 7,
      11, 7, 10, 5, 10, 5, 7, 11, 10, 49, 48, 10, 49, 48, 11, 10, 49, 11, 10, 49, 48, 10, 10, 49,
      11, 10, 5, 10, 5, 10, 7, 11, 7, 10, 5, 10, 5, 7, 7, 11, 10, 49, 48, 10, 49, 48, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysOpsWrite from 0 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf
  excluding []
  by system_instr_replay

end
end IsaWitness.Std.UserView.ConcreteSystemInstr
