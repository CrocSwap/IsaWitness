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
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.DC_ISW_SysOpsWrite_d415f7441de61c87
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 10, 10, 49, 8,
      6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 49,
      48, 11, 10, 49, 48, 11, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.DC_IVAC_SysOpsWrite_9a59a62370daa1c9
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 56, 11, 10, 10, 49, 7, 11, 49, 10, 10, 49, 8,
      6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 49, 10, 49,
      48, 11, 10, 49, 48, 11, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 10, 49,
      11, 10, 5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 7, 11,
      10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 8, 6, 8, 6, 7, 11, 10, 10, 50,
      10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11,
      49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49, 10, 49, 48, 11, 10,
      10, 49, 7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11,
      10, 49, 9, 10, 7, 9, 11, 49, 10, 49, 48, 11, 10, 49, 48, 11, 10, 49, 48, 7]),
  (
    IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf.ArmFull.Functions.DVP_RCTX_SysOpsWrite_a4d7cddd32aa439c
    , #[10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 10, 5, 8, 11, 10, 10, 10, 49,
      11, 10, 5, 10, 5, 7, 7, 10, 7, 7, 11, 10, 10, 49, 7, 11, 49, 49, 10, 10, 49, 8, 6, 8, 6, 8,
      6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10, 49, 9, 10, 7, 9, 11, 10, 10, 5, 10, 5,
      7, 9, 10, 7, 9, 11, 49, 10, 10, 49, 8, 6, 7, 11, 10, 10, 5, 10, 5, 7, 9, 10, 7, 9, 11, 49,
      10, 49, 66, 10, 10, 53, 66, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54, 10, 50,
      10, 66, 59, 7, 8, 10, 10, 50, 10, 7, 11, 7, 10, 5, 7, 8, 6, 8, 8, 10, 66, 10, 5, 10, 50,
      11, 7, 11, 44, 66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 6, 10, 53, 50, 10, 50, 11, 11, 44,
      66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 6, 10, 53,
      50, 11, 7, 10, 53, 50, 10, 53, 50, 8, 6, 10, 10, 50, 10, 7, 10, 7, 7, 8, 6, 8, 8, 10, 49,
      10, 11, 10, 10, 5, 10, 7, 8, 6, 11, 7, 10, 5, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 11, 8, 8,
      10, 50, 8, 7, 10, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 7, 8, 7, 10, 5, 10, 11, 8, 8,
      10, 48, 8, 7, 8, 7, 8, 7, 11, 10, 50, 9, 9, 11, 10, 50, 9, 9, 11, 10, 50, 9, 9, 11, 10, 10,
      49, 7, 11, 49, 10, 10, 49, 8, 6, 8, 6, 7, 11, 10, 10, 50, 10, 7, 7, 9, 10, 7, 9, 11, 10,
      49, 9, 10, 7, 9, 11, 49, 10, 49, 66, 10, 10, 53, 66, 10, 54, 10, 54, 10, 54, 10, 54, 10,
      54, 10, 54, 10, 54, 10, 50, 10, 66, 59, 7, 8, 10, 10, 50, 10, 7, 11, 7, 10, 5, 7, 8, 6, 8,
      8, 10, 66, 10, 5, 10, 50, 11, 7, 11, 44, 66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 6, 10,
      53, 50, 10, 50, 11, 11, 44, 66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7,
      15, 67, 43, 43, 7, 6, 10, 53, 50, 11, 7, 10, 53, 50, 10, 53, 50, 8, 6, 10, 10, 50, 10, 7,
      10, 7, 7, 8, 6, 8, 8, 10, 49, 10, 11, 10, 10, 5, 10, 7, 8, 6, 11, 7, 10, 5, 7, 11, 10, 10,
      50, 7, 9, 10, 7, 9, 11, 8, 8, 10, 50, 8, 7, 10, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8,
      7, 8, 7, 10, 5, 10, 11, 8, 8, 10, 48, 8, 7, 8, 7, 8, 7, 11, 10, 50, 9, 9, 11, 10, 50, 9, 9,
      11, 10, 50, 9, 9, 11, 10, 49, 66, 10, 10, 53, 66, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54,
      10, 54, 10, 54, 10, 50, 10, 66, 59, 7, 8, 10, 10, 50, 10, 7, 11, 7, 10, 5, 7, 8, 6, 8, 8,
      10, 66, 10, 5, 10, 50, 11, 7, 11, 44, 66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 6, 10, 53,
      50, 10, 50, 11, 11, 44, 66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 15,
      67, 43, 43, 7, 6, 10, 53, 50, 11, 7, 10, 53, 50, 10, 53, 50, 8, 6, 10, 10, 50, 10, 7, 10,
      7, 7, 8, 6, 8, 8, 10, 49, 10, 11, 10, 10, 5, 10, 7, 8, 6, 11, 7, 10, 5, 7, 11, 10, 10, 50,
      7, 9, 10, 7, 9, 11, 8, 8, 10, 50, 8, 7, 10, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 7,
      8, 7, 10, 5, 10, 11, 8, 8, 10, 48, 8, 7, 8, 7, 8, 7, 11, 10, 50, 9, 9, 11, 10, 50, 9, 9,
      11, 10, 50, 9, 9, 11, 10, 49, 66, 10, 10, 53, 66, 10, 54, 10, 54, 10, 54, 10, 54, 10, 54,
      10, 54, 10, 54, 10, 50, 10, 66, 59, 7, 8, 10, 10, 50, 10, 7, 11, 7, 10, 5, 7, 8, 6, 8, 8,
      10, 66, 10, 5, 10, 50, 11, 7, 11, 44, 66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 6, 10, 53,
      50, 10, 50, 11, 11, 44, 66, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 15, 67, 43, 43, 7, 15,
      67, 43, 43, 7, 6, 10, 53, 50, 11, 7, 10, 53, 50, 10, 53, 50, 8, 6, 10, 10, 50, 10, 7, 10,
      7, 7, 8, 6, 8, 8, 10, 49, 10, 11, 10, 10, 5, 10, 7, 8, 6, 11, 7, 10, 5, 7, 11, 10, 10, 50,
      7, 9, 10, 7, 9, 11, 8, 8, 10, 50, 8, 7, 10, 8, 6, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 7,
      8, 7, 10, 5, 10, 11, 8, 8, 10, 48, 8, 7, 8, 7, 8, 7, 11, 10, 50, 9, 9, 11, 10, 50, 9, 9,
      11, 10, 50, 9, 9, 7])]

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysOpsWrite from 48 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct)
  as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf
  excluding []
  by system_instr_replay

end
end IsaWitness.Std.UserView.ConcreteSystemInstr
