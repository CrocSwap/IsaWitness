/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrTLBIRangeAll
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
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_RVAALE1_SysOpsWrite_2add4c21d48f4ea4
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 49, 11, 56, 11, 56, 11, 10, 10, 49,
      7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9,
      11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 50, 10, 7, 11, 7, 10, 5, 7, 9, 10, 7, 9, 11, 10, 49,
      9, 10, 7, 9, 11, 49, 10, 10, 49, 7, 11, 10, 50, 10, 50, 10, 49, 48, 10, 50, 10, 50, 10, 49,
      48, 11, 10, 5, 10, 5, 11, 10, 50, 10, 49, 48, 10, 50, 10, 50, 10, 49, 48, 11, 10, 5, 10, 5,
      11, 10, 50, 10, 49, 48, 10, 50, 10, 50, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.TLBI_RVAALE1_SysOpsWrite_57dbaa0ff0b8fdce
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7,
      11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9,
      10, 7, 9, 11, 49, 10, 10, 49, 7, 11, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9,
      11, 10, 49, 9, 10, 7, 9, 11, 10, 50, 10, 50, 10, 49, 48, 10, 50, 10, 50, 10, 49, 48, 10,
      10, 49, 8, 6, 8, 6, 7, 11, 10, 50, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 10, 50, 10,
      50, 10, 49, 48, 10, 50, 10, 50, 10, 49, 48, 11, 10, 5, 10, 5, 11, 10, 50, 10, 49, 48, 10,
      50, 10, 50, 10, 49, 48, 11, 10, 5, 10, 5, 11, 10, 50, 10, 49, 48, 10, 50, 10, 50, 10, 49,
      48, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysOpsWrite from 122 take 2
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf
  excluding []
  by system_instr_replay

end
end IsaWitness.Std.UserView.ConcreteSystemInstr
