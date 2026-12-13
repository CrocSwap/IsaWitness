/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.WkReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! # The decoder's SEE write keeps translation scope, debug-off and the memory premises

A decoder writes `SEE` and advances the oracle counters before it runs an execute body. Nothing that
translation, the debug/profiling-off premise or the memory premises read depends on `SEE`. So
`InScope`, `Debug.Off`, `MemPremises` and the endianness answer carry over from the decoder input to
the decode-prefix state `bumpsState ks {s with regs := Register.SEE.set see s.regs}` at which a
    form's
execute body, and its memory access, run. This follows `CycleAddress`, which does the same for
the fetch prelude's step-advance flags. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception.Drive (Same Keeps)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.UserView.SeeScope

#replay_table wk_SeeKeep [
  (SeeAuto.ArmFull.Functions.AArch64_BlockBBMSupportLevel,
    #[4, 44, 5, 44, 44]),
  (SeeAuto.ArmFull.Functions.AArch64_BlocknTFaults,
    #[4, 44, 5, 1, 4, 5, 4, 52, 1, 4, 52, 1, 4, 44, 4, 44, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions,
    #[4, 44, 4, 45, 4, 45, 44]),
  (SeeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom,
    #[4, 4, 45, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 1, 4, 4, 44, 2, 0, 5, 4, 45, 4, 1,
      5, 1, 4, 45, 1, 1, 5, 4, 5, 1, 44, 3, 4, 1, 3, 2, 4, 4, 47, 48, 4, 4, 44, 1, 4, 5, 4, 45,
      2, 4, 5, 44, 1, 5, 5, 1, 4, 44, 1, 1, 1, 5, 2, 0, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3, 2, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_GetS1TTWParams,
    #[4, 4, 47, 44, 2, 38, 38, 44, 38, 1, 38, 44, 38, 44, 38, 44]),
  (SeeAuto.ArmFull.Functions.AArch64_HaveHPDExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.AArch64_HaveS1TG,
    #[38, 38, 44, 38, 44, 38, 44]),
  (SeeAuto.ArmFull.Functions.AArch64_MaxTxSZ,
    #[4, 44, 2, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_PAMax,
    #[4, 44, 4, 52, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize,
    #[2, 4, 4, 47, 48, 2, 2, 4, 4, 44, 4, 1, 1, 4, 5, 4, 5, 4, 44, 1, 1, 5, 4, 44, 2, 1, 4, 44,
      5, 4, 44, 2, 1, 4, 44, 2, 1, 44, 2, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1DecodeTG0,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1DecodeTG1,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1E0POEnabled,
    #[4, 52, 4, 44, 5, 1, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 44, 5, 4, 45,
      1, 1, 38, 4, 44, 4, 1, 5, 4, 45, 1, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1EPD,
    #[4, 52, 2, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 5, 4, 45, 1, 4, 45, 1, 38,
      5, 4, 45, 1, 4, 45, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1Enabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 44, 4, 1, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 1, 3, 4, 4, 45, 4, 45, 1, 3]),
  (SeeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1MinTxSZ,
    #[4, 4, 44, 1, 5, 1, 4, 4, 44, 4, 1, 1, 2, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1TTBR,
    #[2, 38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 44, 1, 38, 5, 4, 44, 1, 4, 45, 1, 38, 5, 4, 44,
      1, 4, 44, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL10,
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
  (SeeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL2,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2,
      4, 45, 2, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 5, 44, 1, 4, 5, 4, 45, 4, 45, 2, 2, 1, 2, 1, 4, 4, 44, 5,
      44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4,
      4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1,
      4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 5, 4, 45, 2, 1, 2, 1]),
  (SeeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL20,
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
  (SeeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL3,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2, 4, 45, 2, 4,
      4, 44, 4, 1, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 44, 1, 4, 5,
      4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2,
      4, 5, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4,
      44, 4, 5, 4, 45, 1, 1, 2, 1]),
  (SeeAuto.ArmFull.Functions.AlignmentEnforced,
    #[4, 45, 4, 44, 4, 4, 47, 48, 4, 38, 38, 4, 45, 2, 1, 38, 4, 44, 2, 1, 38, 4, 44, 5, 4, 44,
      1, 4, 45, 1, 38, 4, 45, 2, 1, 38, 4, 44, 5, 4, 44, 1, 4, 45, 1, 1]),
  (SeeAuto.ArmFull.Functions.BigEndian,
    #[4, 4, 47, 48, 4, 4, 44, 1, 5, 4, 45, 1, 4, 44, 5, 4, 45, 2, 1, 4, 45, 5, 4, 44, 2, 1, 4,
      44, 2, 1]),
  (SeeAuto.ArmFull.Functions.BranchRecordAllowed,
    #[4, 44, 5, 1, 4, 45, 5, 1, 4, 5, 44, 1, 5, 4, 45, 4, 45, 1, 4, 4, 44, 5, 4, 45, 4, 1, 5, 1,
      4, 44, 4, 1, 5, 4, 45, 1, 1, 1, 5, 1, 2, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 4, 44, 5, 4,
      45, 1, 1, 5, 4, 45, 1, 4, 45, 1, 4, 47, 48]),
  (SeeAuto.ArmFull.Functions.C27bSelect,
    #[39, 2, 20, 2, 2, 2, 20, 35, 2, 2, 2, 23, 2, 23, 2, 20, 29, 52, 20, 20, 29, 47, 30, 29, 54,
      2, 20, 2, 2, 2, 20, 35, 2, 2, 21, 20, 21, 20, 40, 23, 2, 23, 2, 23, 20, 23, 2, 23, 2, 23,
      20, 29, 44, 23]),
  (SeeAuto.ArmFull.Functions.C27bSimpleAllowed,
    #[5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 5, 5, 5, 4, 44, 1, 1, 1, 5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 1]),
  (SeeAuto.ArmFull.Functions.C27cEnsureDebugConfig,
    #[4, 4, 44, 5, 4, 44, 1, 1, 2, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 2,
      0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 4, 52, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4,
      45, 1, 1, 52, 5, 4, 4, 4, 47, 10, 54, 43, 62, 3, 3, 5, 4, 4, 4, 47, 10, 54, 43, 62, 3, 3,
      5, 4, 4, 4, 47, 10, 54, 43, 62, 3, 3]),
  (SeeAuto.ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickBASEOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickBPNOTCTXCMP,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickBPNOTIMPL,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickDATAOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickDEVICETAGSTORE,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickDEVPAGE2,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickINSTRDEVICE,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickLDPOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickLS64UNSUPPORTED,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickMOPSOVERLAP31,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickNVNV1,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickRESBPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickRESTnSZ,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickRESWPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickS2RESMEMATTR,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickSMD,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickShareability,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickVMSR,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickWBOVERLAPLD,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.C47PickWBOVERLAPST,
    #[4, 4, 47, 10, 54, 1]),
  (SeeAuto.ArmFull.Functions.ConstrainUnpredictable,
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
  (SeeAuto.ArmFull.Functions.ConstrainUnpredictableBits,
    #[2, 5, 4, 52, 2, 4, 2, 2, 2, 4, 36, 2, 2, 4, 5, 44, 1, 2, 4, 1, 2, 1, 2, 1, 4, 44, 4, 4, 47,
      44, 1, 4, 4, 47, 44, 4, 4, 47, 10, 48, 1]),
  (SeeAuto.ArmFull.Functions.CurrentSecurityState,
    #[4, 45, 44]),
  (SeeAuto.ArmFull.Functions.DBGOSDLR_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.DBGPRCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.DoubleLockStatus,
    #[4, 44, 5, 1, 4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 4,
      45, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3]),
  (SeeAuto.ArmFull.Functions.EDECCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.EDSCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.EL2Enabled,
    #[4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 4, 44, 1, 3, 1]),
  (SeeAuto.ArmFull.Functions.ELIsInHost,
    #[4, 4, 44, 4, 1, 5, 1, 44, 5, 1, 2, 5, 1, 5, 4, 44, 5, 4, 45, 1, 1, 5, 1, 5, 4, 44, 5, 4,
      45, 4, 45, 1, 1, 4, 44, 4, 47, 48]),
  (SeeAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 47, 48, 4, 4, 47, 48, 4, 44, 38, 38, 2, 2, 4, 52, 1]),
  (SeeAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 44, 5, 1, 5, 1, 4, 44, 5, 1, 4, 44, 2, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 2, 0, 5, 1,
      4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3, 3, 4, 1, 3, 4, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1,
      1, 5, 4, 4, 4, 44, 5, 4, 45, 4, 45, 1, 1, 1, 3, 4, 1, 3, 5, 4, 5, 1, 4, 44, 5, 4, 45, 1, 1,
      3, 4, 1, 3, 4, 5, 4, 45, 5, 4, 45, 2, 1, 2, 1, 2, 1, 38, 38, 4, 5, 44, 1, 1]),
  (SeeAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 44, 44]),
  (SeeAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 44, 5, 1, 4, 44, 5, 1, 4, 45, 1]),
  (SeeAuto.ArmFull.Functions.ExternalInvasiveDebugEnabled,
    #[4, 45, 1]),
  (SeeAuto.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (SeeAuto.ArmFull.Functions.ExternalRootInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 44, 3, 4, 1, 3, 5, 4, 4, 44, 4, 1, 5,
      1, 44, 3, 4, 1, 3]),
  (SeeAuto.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled,
    #[4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (SeeAuto.ArmFull.Functions.HSCTLR_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint,
    #[4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3]),
  (SeeAuto.ArmFull.Functions.Halted,
    #[4, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1]),
  (SeeAuto.ArmFull.Functions.HaltingAllowed,
    #[4, 4, 44, 5, 1, 44, 5, 1, 4, 44, 38, 38, 44, 38, 44, 38, 44, 38, 44]),
  (SeeAuto.ArmFull.Functions.HasArchVersion,
    #[38, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45,
      38, 45, 38, 45, 38, 45, 38, 45]),
  (SeeAuto.ArmFull.Functions.Have128BitDescriptorExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.Have52BitIPAAndPASpaceExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.Have52BitPAExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.Have52BitVAExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.Have56BitPAExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.Have56BitVAExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveAArch32,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 44, 5, 44, 5, 44, 44]),
  (SeeAuto.ArmFull.Functions.HaveAArch64,
    #[4, 44, 2, 0, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 4, 1, 3, 4, 44, 3]),
  (SeeAuto.ArmFull.Functions.HaveAIEExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveAccessFlagUpdateExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveBRBEv1p1,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveBlockBBM,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveDirtyBitModifierExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveDoubleLock,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveE0PDExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveECVExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveEL,
    #[5, 1, 5, 4, 44, 5, 1, 44, 4, 44, 5, 1, 44]),
  (SeeAuto.ArmFull.Functions.HaveFeatCMOW,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveFeatHCX,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveFeatMEC,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveFeatSCTLR2,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveFeatTCR2,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveFeatXS,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveMTE2Ext,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveMTE4Ext,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveMTEAsymFaultExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveNV2Ext,
    #[44]),
  (SeeAuto.ArmFull.Functions.HavePACExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HavePAN3Ext,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveRME,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveS1PIExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveS1POExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveSVE,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveSecureState,
    #[4, 44, 5, 44, 4, 4, 44, 5, 4, 44, 1, 1, 2, 1]),
  (SeeAuto.ArmFull.Functions.HaveSmallTranslationTableExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveStatisticalProfiling,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveTHExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveTME,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.HaveVirtHostExt,
    #[44]),
  (SeeAuto.ArmFull.Functions.Havev8p9Debug,
    #[44]),
  (SeeAuto.ArmFull.Functions.HighestEL,
    #[4, 44, 5, 1, 4, 44, 2, 1]),
  (SeeAuto.ArmFull.Functions.ImpDefBits,
    #[5, 4, 52, 4, 44, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4, 45, 1, 5, 4,
      52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4,
      45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 45, 5, 4, 52, 1, 1, 5, 4, 52, 4, 45,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 1,
      5, 1, 4, 50, 50]),
  (SeeAuto.ArmFull.Functions.ImpDefBool,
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
  (SeeAuto.ArmFull.Functions.ImpDefInt,
    #[5, 44, 5, 44, 5, 45, 5, 44, 5, 45, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5,
      45, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 1, 5, 1, 4, 50, 50]),
  (SeeAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 45, 1]),
  (SeeAuto.ArmFull.Functions.IsHCRXEL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (SeeAuto.ArmFull.Functions.IsSCTLR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (SeeAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 44, 5, 4, 44, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1, 5, 1, 44]),
  (SeeAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 44, 5, 44, 1, 5, 4, 44, 5, 4, 4, 44, 4, 1, 5, 4, 45, 1, 1, 2, 1, 44, 1]),
  (SeeAuto.ArmFull.Functions.IsTCR2EL1Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 45, 1, 1,
      2, 1]),
  (SeeAuto.ArmFull.Functions.IsTCR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (SeeAuto.ArmFull.Functions.PhysicalCountInt,
    #[4, 45, 1]),
  (SeeAuto.ArmFull.Functions.ProfilingBufferEnabled,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 44, 5, 1, 4, 44, 38, 38, 2, 2, 4, 4, 47, 48, 4, 44, 4, 5, 4,
      45, 4, 44, 2, 1, 4, 45, 2, 1, 4, 4, 47, 48, 2, 4, 44, 4, 1, 4, 1, 2, 0, 5, 4, 45, 1, 1, 5,
      4, 4, 45, 1, 3, 4, 1, 3]),
  (SeeAuto.ArmFull.Functions.ProfilingBufferOwner,
    #[4, 4, 47, 44, 4, 44, 4, 5, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 4, 45, 2, 4, 5, 1, 4, 44, 4,
      1, 1, 5, 4, 44, 38, 38, 1, 1, 4, 45, 2, 1, 2, 2, 1, 4, 44, 2, 1, 4, 4, 47, 48, 4, 4, 44, 5,
      5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 1, 1]),
  (SeeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR,
    #[2, 5, 4, 5, 44, 1, 1, 5, 1, 38, 60, 9, 61, 37, 37, 4, 5, 44, 1, 1, 9, 61, 37, 37, 4, 5, 44,
      1, 1, 9, 61, 37, 37, 4, 5, 44, 1, 1, 0, 1]),
  (SeeAuto.ArmFull.Functions.S1TranslationRegime,
    #[5, 1, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 44, 3, 4, 1, 3, 5, 1, 4, 4, 44, 5, 44, 1, 2, 1]),
  (SeeAuto.ArmFull.Functions.S1TranslationRegime__1,
    #[4, 45, 44]),
  (SeeAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 44, 4, 52, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 2, 1, 45, 1]),
  (SeeAuto.ArmFull.Functions.SCTLR_NS_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.SCTLR_read,
    #[4, 4, 47, 48, 2, 4, 5, 45, 5, 45, 5, 45, 4, 44, 1, 1]),
  (SeeAuto.ArmFull.Functions.SCTLR_read__1,
    #[4, 44, 44]),
  (SeeAuto.ArmFull.Functions.SCTLR_read__2,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 4, 45, 2, 2, 2, 1, 4, 44, 2, 2, 2, 1]),
  (SeeAuto.ArmFull.Functions.SDER32_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[44]),
  (SeeAuto.ArmFull.Functions.SecurityStateAtEL,
    #[39, 20, 20, 29, 47, 29, 48, 20, 29, 44, 2, 0, 20, 29, 44, 21, 20, 29, 44, 2, 23, 21, 23,
      20, 21, 23, 29, 44, 20, 29, 52, 20, 29, 44, 21, 20, 29, 45, 2, 23, 20, 29, 45, 2, 23, 21,
      20, 21, 40, 20, 29, 45, 20, 29, 44, 2, 38, 60, 22, 61, 37, 37, 20, 29, 44, 21, 40, 29, 44,
      22, 61, 37, 37, 40, 22, 61, 37, 37, 40, 0, 29, 44, 3, 3]),
  (SeeAuto.ArmFull.Functions.StatisticalProfilingEnabled,
    #[4, 45, 44]),
  (SeeAuto.ArmFull.Functions.StatisticalProfilingEnabled__1,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 4, 44, 4, 1, 2, 0, 5, 1, 4, 44, 1, 5, 4, 1, 3, 4, 44, 3, 5,
      1, 4, 4, 44, 5, 4, 45, 1, 1, 4, 44, 38, 38, 2, 2, 4, 5, 1, 4, 44, 1, 5, 1, 4, 4, 47, 48, 2,
      4, 5, 4, 44, 1, 5, 4, 45, 2, 1, 5, 4, 45, 2, 1, 5, 5, 4, 45, 1, 4, 45, 1, 1, 1]),
  (SeeAuto.ArmFull.Functions.TTBR0_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (SeeAuto.ArmFull.Functions.TTBR0_EL2_read,
    #[4, 45, 4, 45, 2, 1]),
  (SeeAuto.ArmFull.Functions.TTBR0_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (SeeAuto.ArmFull.Functions.TTBR1_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (SeeAuto.ArmFull.Functions.TTBR1_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (SeeAuto.ArmFull.Functions.TranslationRegime,
    #[5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 1, 5, 4, 4, 44, 4, 1, 5, 44, 1, 5, 1, 4, 44, 2, 1, 4,
      44, 4, 47, 44]),
  (SeeAuto.ArmFull.Functions.Unreachable,
    #[4, 50, 50]),
  (SeeAuto.ArmFull.Functions.UsingAArch32,
    #[4, 45, 2, 4, 44, 2, 0, 4, 44, 2, 0, 1, 5, 4, 52, 3, 3, 5, 4, 52, 3, 3]),
  (SeeAuto.ArmFull.Functions.__IMPDEF_bits,
    #[10, 44]),
  (SeeAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[44]),
  (SeeAuto.ArmFull.Functions.__IMPDEF_integer,
    #[44]),
  (SeeAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 47, 48]),
  (SeeAuto.ArmFull.Functions.__UNKNOWN_integer,
    #[4, 47, 48]),
  (SeeAuto.ArmFull.Functions.getNumBreakpoints,
    #[4, 44, 45]),
  (SeeAuto.ArmFull.Functions.getNumCtxBreakpoints,
    #[4, 44, 45]),
  (SeeAuto.ArmFull.Functions.getNumWatchpoints,
    #[4, 44, 45]),
  (SeeAuto.ArmFull.Functions.undefined_Constraint,
    #[53]),
  (SeeAuto.ArmFull.Functions.undefined_MAIRType,
    #[48]),
  (SeeAuto.ArmFull.Functions.undefined_Regime,
    #[53]),
  (SeeAuto.ArmFull.Functions.undefined_S1PIRType,
    #[48]),
  (SeeAuto.ArmFull.Functions.undefined_S1TTWParams,
    #[4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 44, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 44, 1]),
  (SeeAuto.ArmFull.Functions.undefined_SCTLR_Type,
    #[48]),
  (SeeAuto.ArmFull.Functions.undefined_SecurityState,
    #[53]),
  (SeeAuto.ArmFull.Functions.undefined_TGx,
    #[53]),
  (SeeAuto.ArmFull.Functions.undefined_TTBR0_Type,
    #[48]),
  (SeeAuto.ArmFull.Functions.undefined_TTBR1_Type,
    #[48])]

write_keep SeeKeep : Register.SEE

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.EDSCR_read SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.EDECCR_read SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.TranslationRegime SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.EL2Enabled SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.HaveRME SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR SeeKeep SeeAuto
    by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.Have52BitPAExt SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_PAMax SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto <;>
  first | exact LocAlg.regmap_set_comm _ (by decide) _ _ | exact (LocAlg.regmap_set_comm _
                                                                  (by decide) _ _).symm
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize SeeKeep SeeAuto
    by wk_replay SeeKeep SeeAuto <;>
  first | exact LocAlg.regmap_set_comm _ (by decide) _ _ | exact (LocAlg.regmap_set_comm _
                                                                  (by decide) _ _).symm
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto <;>
  first | exact LocAlg.regmap_set_comm _ (by decide) _ _ | exact (LocAlg.regmap_set_comm _
                                                                  (by decide) _ _).symm
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions SeeKeep SeeAuto
    by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint SeeKeep SeeAuto
    by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.CurrentSecurityState SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.AlignmentEnforced SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto
#prop_gen ArmFull.Functions.BigEndian SeeKeep SeeAuto by wk_replay SeeKeep SeeAuto

/-- The translation configuration does not read `SEE`. -/
theorem cfgAt_See (s : State) (see : Int) (va : BitVec 64) :
    cfgAt (W Register.SEE see s) va = cfgAt s va := by
  unfold cfgAt
  simp only
      [FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.SEE see s).regs = Register.__tlb_enabled.get s.regs
        from rfl,
    show Register.TCR_EL1.get (W Register.SEE see s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.SEE see s).regs = Register.TCR_EL2.get s.regs from rfl]

/-- A data or fetch access stays in translation scope across a `SEE` write. -/
theorem inScope_See {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} (see : Int)
    (hs : InScope s va acc c) : InScope (W Register.SEE see s) va acc c := by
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
  · simpa only [cfgAt_See] using hs.cfg
  · simpa only [FetchCongr.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
  · simpa only [FetchCongr.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
  · simpa only [FetchCongr.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
      FetchCongr.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
      show Register.MDSCR_EL1.get (W Register.SEE see s).regs = Register.MDSCR_EL1.get s.regs
        from rfl] using hs.debugQuiet

/-- The debug/profiling-off premise survives a `SEE` write. -/
theorem off_See {s : State} (see : Int) (h : Debug.Off s) : Debug.Off (W Register.SEE see s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.noHalt.edscr
  exact ⟨h.mdscr, ⟨⟨word, CycleAddress.answers_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.EDSCR_read _)) s see edscr, hde, tda, status⟩,
    CycleAddress.answers_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.EDECCR_read _)) s see
        h.noHalt.edeccr,
    h.noHalt.edecr⟩,
    CycleAddress.answers_write
        ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s see h.speOff,
    h.speIdle,
    CycleAddress.answers_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.BranchRecordAllowed _))
      s see h.brbeOff⟩

/-- The memory premises survive a `SEE` write. -/
theorem memPremises_See {s : State} (see : Int) (h : Mem.Store.MemPremises s) :
    Mem.Store.MemPremises (W Register.SEE see s) :=
  ⟨h.lse2, h.noMTE2, by
    simpa only [FetchCongr.runVal_write
      ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.AlignmentEnforced _))] using h.noAlignCheck⟩

/-- The endianness answer does not read `SEE`. -/
theorem bigEndian_See (s : State) (see : Int) (kind : AccessType) :
    runVal (BigEndian kind) (W Register.SEE see s) = runVal (BigEndian kind) s :=
  FetchCongr.runVal_write ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.BigEndian _)) see s

/-! ## The decode-prefix state -/

/-- The decode-prefix state a form's execute body starts from. -/
private theorem decodePrefix_frame (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs ∧ (BtiStep.bumpsState ks s).mem = s.mem ∧
    (BtiStep.bumpsState ks s).tags = s.tags ∧ (BtiStep.bumpsState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih _

private theorem decodePrefix_same (see : Int) (ks : List Nat) (s : State) :
    Same (W Register.SEE see s) (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs})
        := by
  obtain ⟨r, m, g, e⟩ := decodePrefix_frame ks {s with regs := Register.SEE.set see s.regs}
  exact ⟨r, m, g, e⟩

private theorem answers_same {α : Type} {q : SailM α} {s t : State} {v : α}
    (h : Debug.Answers q s v) (same : Same s t) : Debug.Answers q t v := by
  intro u hu
  obtain ⟨r1, m1, g1, e1⟩ := same
  obtain ⟨r2, m2, g2, e2⟩ := hu
  exact h u ⟨r2.trans r1, m2.trans m1, g2.trans g1, e2.trans e1⟩

/-- Translation scope at the decode-prefix state. -/
theorem inScope_decodePrefix {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (see : Int) (ks : List Nat) (hs : InScope s va acc c) :
    InScope (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs}) va acc c := by
  obtain ⟨r, m, -, -⟩ := decodePrefix_same see ks s
  exact Proof.inScope_same_regs_mem (inScope_See see hs) r m

/-- The debug/profiling-off premise at the decode-prefix state. -/
theorem off_decodePrefix {s : State} (see : Int) (ks : List Nat) (h : Debug.Off s) :
    Debug.Off (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs}) := by
  have same := decodePrefix_same see ks s
  have base := off_See see h
  obtain ⟨word, edscr, hde, tda, status⟩ := base.noHalt.edscr
  have r := same.1
  exact ⟨by rw [r]; exact base.mdscr,
    ⟨⟨word, answers_same edscr same, hde, tda, status⟩, answers_same base.noHalt.edeccr same,
      by rw [r]; exact base.noHalt.edecr⟩,
    answers_same base.speOff same, by rw [r]; exact base.speIdle,
    by rw [r]; exact answers_same base.brbeOff same⟩

/-- The memory premises at the decode-prefix state. -/
theorem memPremises_decodePrefix {s : State} (see : Int) (ks : List Nat)
    (el0 : s.regs.PSTATE.EL = 0#2) (h : Mem.Store.MemPremises s) :
    Mem.Store.MemPremises (BtiStep.bumpsState ks {s with regs := Register.SEE.set see s.regs}) := by
  have base := memPremises_See see h
  obtain ⟨r, -, -, -⟩ := decodePrefix_same see ks s
  refine ⟨by rw [r]; exact base.lse2, by rw [r]; exact base.noMTE2, ?_⟩
  exact (Mem.Store.runVal_regs (Mem.Store.alignmentEnforced_det (W Register.SEE see s) el0) r).trans
    base.noAlignCheck



end IsaWitness.Std.UserView.SeeScope
