/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.WkReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! # Bookkeeping writes keep translation scope and the release walk queries

The instruction fetch and the per-instruction setup (`userMid`) change only the bookkeeping fields
`CycleExecuteFrames.bookkeepingReg` names: step, branch-type and guarded-page flags, the current
instruction record, and the PMU/SPE/BRBE sample state. Translation does not read them. So `cfgAt`,
`InScope` and the stage-1 walk queries are the same before and after such a write. With `SeeScope`
this carries translation scope from a pre-fetch cut to the decode-prefix state without evaluating
any concrete register file. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.UserView.CycleExecuteFrames (bookkeepingReg BookKeep)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.UserView.BookScope

#replay_table wk_BookKeep [
  (BookScopeAuto.ArmFull.Functions.AArch64_BlockBBMSupportLevel,
    #[4, 44, 5, 44, 44]),
  (BookScopeAuto.ArmFull.Functions.AArch64_BlocknTFaults,
    #[4, 44, 5, 1, 4, 5, 4, 52, 1, 4, 52, 1, 4, 44, 4, 44, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions,
    #[4, 44, 4, 45, 4, 45, 44]),
  (BookScopeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom,
    #[4, 4, 45, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 1, 4, 4, 44, 2, 0, 5, 4, 45, 4, 1,
      5, 1, 4, 45, 1, 1, 5, 4, 5, 1, 44, 3, 4, 1, 3, 2, 4, 4, 47, 48, 4, 4, 44, 1, 4, 5, 4, 45,
      2, 4, 5, 44, 1, 5, 5, 1, 4, 44, 1, 1, 1, 5, 2, 0, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_GetS1TTWParams,
    #[4, 4, 47, 44, 2, 38, 38, 44, 38, 1, 38, 44, 38, 44, 38, 44]),
  (BookScopeAuto.ArmFull.Functions.AArch64_HaveHPDExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.AArch64_HaveS1TG,
    #[38, 38, 44, 38, 44, 38, 44]),
  (BookScopeAuto.ArmFull.Functions.AArch64_MaxTxSZ,
    #[4, 44, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_PAMax,
    #[4, 44, 4, 52, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize,
    #[2, 4, 4, 47, 48, 2, 2, 4, 4, 44, 4, 1, 1, 4, 5, 4, 5, 4, 44, 1, 1, 5, 4, 44, 2, 1, 4, 44,
      5, 4, 44, 2, 1, 4, 44, 2, 1, 44, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1DecodeTG0,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1DecodeTG1,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1E0POEnabled,
    #[4, 52, 4, 44, 5, 1, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 44, 5, 4, 45,
      1, 1, 38, 4, 44, 4, 1, 5, 4, 45, 1, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1EPD,
    #[4, 52, 2, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 5, 4, 45, 1, 4, 45, 1, 38,
      5, 4, 45, 1, 4, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1Enabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 44, 4, 1, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 1, 3, 4, 4, 45, 4, 45, 1, 3]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1MinTxSZ,
    #[4, 4, 44, 1, 5, 1, 4, 4, 44, 4, 1, 1, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1TTBR,
    #[2, 38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 44, 1, 38, 5, 4, 44, 1, 4, 45, 1, 38, 5, 4, 44,
      1, 4, 44, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL10,
    #[4, 4, 47, 44, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 5, 4, 45, 4, 44, 2, 4, 45, 2,
      4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 4, 44, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5,
      4, 45, 1, 1, 2, 4, 5, 4, 44, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 1, 4, 45, 4, 44, 2, 4, 45, 2,
      4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 4, 44, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5,
      4, 45, 1, 1, 2, 4, 5, 4, 44, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 1, 4, 45, 2, 4, 44, 4, 5, 4,
      45, 2, 1, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 4,
      44, 5, 4, 44, 4, 1, 5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 4, 44, 4,
      5, 4, 45, 1, 1, 2, 1, 1, 4, 44, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 4, 45, 5, 4,
      44, 2, 1, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4,
      44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 5, 2, 1, 4, 4, 44, 5,
      44, 1, 4, 5, 4, 45, 1, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 5, 4, 45, 2, 1, 1, 1, 4, 44, 4, 5,
      4, 5, 4, 45, 1, 1, 2, 1, 2, 1, 4, 4, 44, 4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44,
      4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL2,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2,
      4, 45, 2, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 5, 44, 1, 4, 5, 4, 45, 4, 45, 2, 2, 1, 2, 1, 4, 4, 44, 5,
      44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4,
      4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1,
      4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 5, 4, 45, 2, 1, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL20,
    #[4, 4, 47, 44, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 5, 4, 45, 4, 44, 2, 4, 45, 2,
      4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 4, 44, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5,
      4, 45, 1, 1, 2, 4, 5, 4, 44, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 1, 4, 45, 4, 44, 2, 4, 45, 2,
      4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 4, 44, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5,
      4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 1, 4, 45, 2, 4, 44, 4, 5, 4,
      45, 2, 1, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 4,
      44, 5, 4, 44, 4, 1, 5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 1, 2, 1,
      4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 44, 4, 5, 4, 45, 4,
      45, 2, 1, 1, 2, 4, 5, 44, 1, 4, 5, 4, 45, 4, 45, 2, 2, 1, 2, 1, 4, 5, 2, 1, 4, 4, 44, 5,
      44, 1, 4, 5, 4, 45, 1, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 5,
      4, 45, 1, 1, 2, 1, 2, 1, 4, 4, 44, 4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 4, 1,
      5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4,
      1, 5, 44, 1, 5, 4, 5, 4, 45, 1, 4, 45, 1, 2, 1, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL3,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2, 4, 45, 2, 4,
      4, 44, 4, 1, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 44, 1, 4, 5,
      4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2,
      4, 5, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4,
      44, 4, 5, 4, 45, 1, 1, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.C27cEnsureDebugConfig,
    #[4, 4, 44, 5, 4, 44, 1, 1, 2, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 2,
      0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 4, 52, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4,
      45, 1, 1, 52, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4,
      4, 47, 10, 54, 43, 3, 3]),
  (BookScopeAuto.ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickBASEOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickBPNOTCTXCMP,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickBPNOTIMPL,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickDATAOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickDEVICETAGSTORE,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickDEVPAGE2,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickINSTRDEVICE,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickLDPOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickLS64UNSUPPORTED,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickMOPSOVERLAP31,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickNVNV1,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickRESBPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickRESTnSZ,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickRESWPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickS2RESMEMATTR,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickSMD,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickShareability,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickVMSR,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickWBOVERLAPLD,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.C47PickWBOVERLAPST,
    #[4, 4, 47, 10, 54, 1]),
  (BookScopeAuto.ArmFull.Functions.ConstrainUnpredictable,
    #[38, 38, 44, 38, 44, 38, 44, 38, 44, 38, 44, 38, 44, 38, 44, 38, 44, 38, 4, 50, 50, 38, 4,
      50, 50, 38, 4, 50, 50, 38, 44, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50,
      38, 44, 38, 4, 50, 50, 38, 44, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50,
      38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50,
      38, 44, 38, 4, 50, 50, 38, 4, 50, 50, 38, 44, 38, 4, 50, 50, 38, 4, 50, 50, 38, 44, 38, 4,
      50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 44, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50,
      38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 44, 38, 4,
      50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 44,
      38, 44, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4,
      50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 44, 38, 4, 50, 50, 38, 4, 50, 50,
      38, 44, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4, 50, 50, 38, 4,
      50, 50, 38, 44, 38, 4, 50, 50, 38, 4, 50, 50]),
  (BookScopeAuto.ArmFull.Functions.CurrentSecurityState,
    #[4, 45, 44]),
  (BookScopeAuto.ArmFull.Functions.DBGOSDLR_read,
    #[4, 45, 4, 45, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.DBGPRCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.DoubleLockStatus,
    #[4, 44, 5, 1, 4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 4,
      45, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3]),
  (BookScopeAuto.ArmFull.Functions.EDSCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.EL2Enabled,
    #[4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 4, 44, 1, 3, 1]),
  (BookScopeAuto.ArmFull.Functions.ELIsInHost,
    #[4, 4, 44, 4, 1, 5, 1, 44, 5, 1, 2, 5, 1, 5, 4, 44, 5, 4, 45, 1, 1, 5, 1, 5, 4, 44, 5, 4,
      45, 4, 45, 1, 1, 4, 44, 4, 47, 48]),
  (BookScopeAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 47, 48, 4, 4, 47, 48, 4, 44, 38, 38, 2, 2, 4, 52, 1]),
  (BookScopeAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 44, 5, 1, 5, 1, 4, 44, 5, 1, 4, 44, 2, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 2, 0, 5, 1,
      4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3, 3, 4, 1, 3, 4, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1,
      1, 5, 4, 4, 4, 44, 5, 4, 45, 4, 45, 1, 1, 1, 3, 4, 1, 3, 5, 4, 5, 1, 4, 44, 5, 4, 45, 1, 1,
      3, 4, 1, 3, 4, 5, 4, 45, 5, 4, 45, 2, 1, 2, 1, 2, 1, 38, 38, 4, 5, 44, 1, 1]),
  (BookScopeAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 44, 44]),
  (BookScopeAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 44, 5, 1, 4, 44, 5, 1, 4, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.ExternalInvasiveDebugEnabled,
    #[4, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (BookScopeAuto.ArmFull.Functions.ExternalRootInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 44, 3, 4, 1, 3, 5, 4, 4, 44, 4, 1, 5,
      1, 44, 3, 4, 1, 3]),
  (BookScopeAuto.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled,
    #[4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (BookScopeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint,
    #[4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3]),
  (BookScopeAuto.ArmFull.Functions.Halted,
    #[4, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1]),
  (BookScopeAuto.ArmFull.Functions.HaltingAllowed,
    #[4, 4, 44, 5, 1, 44, 5, 1, 4, 44, 38, 38, 44, 38, 44, 38, 44, 38, 44]),
  (BookScopeAuto.ArmFull.Functions.HasArchVersion,
    #[38, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45,
      38, 45, 38, 45, 38, 45, 38, 45]),
  (BookScopeAuto.ArmFull.Functions.Have128BitDescriptorExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.Have52BitIPAAndPASpaceExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.Have52BitPAExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.Have52BitVAExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.Have56BitPAExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.Have56BitVAExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 44, 5, 44, 5, 44, 44]),
  (BookScopeAuto.ArmFull.Functions.HaveAArch64,
    #[4, 44, 2, 0, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 4, 1, 3, 4, 44, 3]),
  (BookScopeAuto.ArmFull.Functions.HaveAIEExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveAccessFlagUpdateExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveBlockBBM,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveDirtyBitModifierExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveDoubleLock,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveE0PDExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveEL,
    #[5, 1, 5, 4, 44, 5, 1, 44, 4, 44, 5, 1, 44]),
  (BookScopeAuto.ArmFull.Functions.HaveFeatCMOW,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveFeatHCX,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveFeatMEC,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveFeatSCTLR2,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveFeatTCR2,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveFeatXS,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveMTE2Ext,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveMTE4Ext,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HavePACExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HavePAN3Ext,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveRME,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveS1PIExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveS1POExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveSVE,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveSecureState,
    #[4, 44, 5, 44, 4, 4, 44, 5, 4, 44, 1, 1, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.HaveSmallTranslationTableExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveTHExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveTME,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HaveVirtHostExt,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.Havev8p9Debug,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.HighestEL,
    #[4, 44, 5, 1, 4, 44, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.ImpDefBits,
    #[5, 4, 52, 4, 44, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4, 45, 1, 5, 4,
      52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4,
      45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 45, 5, 4, 52, 1, 1, 5, 4, 52, 4, 45,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 1,
      5, 1, 4, 50, 50]),
  (BookScopeAuto.ArmFull.Functions.ImpDefBool,
    #[5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 45, 5, 1, 5, 45, 5,
      4, 44, 4, 1, 5, 1, 4, 44, 1, 5, 4, 44, 1, 5, 4, 44, 1, 5, 4, 44, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 45, 5, 45, 5, 4, 45, 5, 45, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5,
      45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 45, 5, 45, 5, 1, 5, 45,
      5, 45, 5, 4, 45, 4, 1, 5, 4, 45, 1, 1, 5, 4, 45, 4, 1, 5, 4, 45, 1, 1, 5, 45, 5, 45, 5, 45,
      5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 45, 5, 45, 5, 45, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5,
      45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 45, 5, 1, 5, 45, 5, 45, 5, 45, 5, 1, 5, 45, 5, 45, 5, 45, 5, 45, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 44, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1,
      5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 44, 1, 5, 1, 5, 1, 5,
      1, 5, 45, 5, 45, 5, 4, 4, 45, 5, 1, 45, 1, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45, 5, 45,
      5, 1, 5, 45, 5, 1, 5, 1, 5, 45, 5, 45, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5,
      1, 4, 50, 50]),
  (BookScopeAuto.ArmFull.Functions.ImpDefInt,
    #[5, 44, 5, 44, 5, 45, 5, 44, 5, 45, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5,
      45, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 1, 5, 1, 4, 50, 50]),
  (BookScopeAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.IsHCRXEL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (BookScopeAuto.ArmFull.Functions.IsSCTLR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (BookScopeAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 44, 5, 4, 44, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1, 5, 1, 44]),
  (BookScopeAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 44, 5, 44, 1, 5, 4, 44, 5, 4, 4, 44, 4, 1, 5, 4, 45, 1, 1, 2, 1, 44, 1]),
  (BookScopeAuto.ArmFull.Functions.IsTCR2EL1Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 45, 1, 1,
      2, 1]),
  (BookScopeAuto.ArmFull.Functions.IsTCR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (BookScopeAuto.ArmFull.Functions.PhysicalCountInt,
    #[4, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR,
    #[2, 5, 4, 5, 44, 1, 1, 5, 1, 38, 60, 9, 61, 37, 37, 4, 5, 44, 1, 1, 9, 61, 37, 37, 4, 5, 44,
      1, 1, 9, 61, 37, 37, 4, 5, 44, 1, 1, 0, 1]),
  (BookScopeAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 44, 4, 52, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 2, 1, 45, 1]),
  (BookScopeAuto.ArmFull.Functions.SDER32_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.SecurityStateAtEL,
    #[39, 20, 20, 29, 47, 29, 48, 20, 29, 44, 2, 0, 20, 29, 44, 21, 20, 29, 44, 2, 23, 21, 23,
      20, 21, 23, 29, 44, 20, 29, 52, 20, 29, 44, 21, 20, 29, 45, 2, 23, 20, 29, 45, 2, 23, 21,
      20, 21, 40, 20, 29, 45, 20, 29, 44, 2, 38, 60, 22, 61, 37, 37, 20, 29, 44, 21, 40, 29, 44,
      22, 61, 37, 37, 40, 22, 61, 37, 37, 40, 0, 29, 44, 3, 3]),
  (BookScopeAuto.ArmFull.Functions.TTBR0_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.TTBR0_EL2_read,
    #[4, 45, 4, 45, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.TTBR0_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (BookScopeAuto.ArmFull.Functions.TTBR1_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (BookScopeAuto.ArmFull.Functions.TTBR1_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (BookScopeAuto.ArmFull.Functions.TranslationRegime,
    #[5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 1, 5, 4, 4, 44, 4, 1, 5, 44, 1, 5, 1, 4, 44, 2, 1, 4,
      44, 4, 47, 44]),
  (BookScopeAuto.ArmFull.Functions.Unreachable,
    #[4, 50, 50]),
  (BookScopeAuto.ArmFull.Functions.__IMPDEF_bits,
    #[10, 44]),
  (BookScopeAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.__IMPDEF_integer,
    #[44]),
  (BookScopeAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 47, 48]),
  (BookScopeAuto.ArmFull.Functions.__UNKNOWN_integer,
    #[4, 47, 48]),
  (BookScopeAuto.ArmFull.Functions.getNumBreakpoints,
    #[4, 44, 45]),
  (BookScopeAuto.ArmFull.Functions.getNumCtxBreakpoints,
    #[4, 44, 45]),
  (BookScopeAuto.ArmFull.Functions.getNumWatchpoints,
    #[4, 44, 45]),
  (BookScopeAuto.ArmFull.Functions.undefined_MAIRType,
    #[48]),
  (BookScopeAuto.ArmFull.Functions.undefined_Regime,
    #[53]),
  (BookScopeAuto.ArmFull.Functions.undefined_S1PIRType,
    #[48]),
  (BookScopeAuto.ArmFull.Functions.undefined_S1TTWParams,
    #[4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 44, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 44, 1]),
  (BookScopeAuto.ArmFull.Functions.undefined_TGx,
    #[53]),
  (BookScopeAuto.ArmFull.Functions.undefined_TTBR0_Type,
    #[48]),
  (BookScopeAuto.ArmFull.Functions.undefined_TTBR1_Type,
    #[48])]

#prop_gen ArmFull.Functions.TranslationRegime BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.EL2Enabled BookKeep BookScopeAuto by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.HaveRME BookKeep BookScopeAuto by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD BookKeep BookScopeAuto by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.Have52BitPAExt BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_PAMax BookKeep BookScopeAuto by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto
#prop_gen ArmFull.Functions.CurrentSecurityState BookKeep BookScopeAuto
    by wk_replay BookKeep BookScopeAuto

/-- The translation configuration does not read the bookkeeping fields. -/
theorem cfgAt_Book (s : State) (r : Regs) (va : BitVec 64) :
    cfgAt (W bookkeepingReg r s) va = cfgAt s va := by
  unfold cfgAt
  simp only
      [FetchCongr.runVal_write ((BookKeep.iff _).1
                                (BookScopeAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W bookkeepingReg r s).regs = Register.__tlb_enabled.get s.regs
        from rfl,
    show Register.TCR_EL1.get (W bookkeepingReg r s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W bookkeepingReg r s).regs = Register.TCR_EL2.get s.regs from rfl]

/-- A data or fetch access stays in translation scope across a bookkeeping write. -/
theorem inScope_Book {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (r : Regs)
    (hs : InScope s va acc c) : InScope (W bookkeepingReg r s) va acc c := by
  refine {
    cfg := ?_
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := ?_
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := ?_
    noSPE := hs.noSPE
    debugQuiet := ?_
    descMem := hs.descMem }
  · simpa only [cfgAt_Book] using hs.cfg
  · simpa only [FetchCongr.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
  · simpa only [FetchCongr.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
  · simpa only [FetchCongr.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
      FetchCongr.runVal_write
      ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
      show Register.MDSCR_EL1.get (W bookkeepingReg r s).regs = Register.MDSCR_EL1.get s.regs
        from rfl] using hs.debugQuiet

/-- The stage-1 walk queries do not read the bookkeeping fields. -/
theorem walkQueries_Book (s : State) (r : Regs) (regime : Regime) (ss : SecurityState)
    (va : BitVec 64) :
    runVal (AArch64_GetS1TTWParams regime ss va) (W bookkeepingReg r s) =
        runVal (AArch64_GetS1TTWParams regime ss va) s ∧
      runVal (AArch64_S1EPD regime va) (W bookkeepingReg r s) = runVal (AArch64_S1EPD regime va) s ∧
      runVal (AArch64_S1TTBR regime va) (W bookkeepingReg r s) = runVal (AArch64_S1TTBR regime va) s
          :=
  ⟨FetchCongr.runVal_write ((BookKeep.iff _).1
                            (BookScopeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)) r s,
    FetchCongr.runVal_write ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1EPD _ _))
        r s,
    FetchCongr.runVal_write
        ((BookKeep.iff _).1 (BookScopeAuto.ArmFull.Functions.AArch64_S1TTBR _ _)) r s⟩


end IsaWitness.Std.UserView.BookScope
