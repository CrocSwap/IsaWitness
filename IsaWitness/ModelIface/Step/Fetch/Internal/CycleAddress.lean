/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchCongr
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleFrameBase

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.WkReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! The instruction-fetch address prelude preserves user readiness and translation scope.
The model writes the two step-advance flags before reading the PC. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception.Drive (Same Keeps)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.Std.UserView.CycleAddress

#replay_table wk_AdvanceITKeep [
  (AdvanceITAuto.ArmFull.Functions.AArch64_BlockBBMSupportLevel,
    #[4, 44, 5, 44, 44]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_BlocknTFaults,
    #[4, 44, 5, 1, 4, 5, 4, 52, 1, 4, 52, 1, 4, 44, 4, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions,
    #[4, 44, 4, 45, 4, 45, 44]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom,
    #[4, 4, 45, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 1, 4, 4, 44, 2, 0, 5, 4, 45, 4, 1,
      5, 1, 4, 45, 1, 1, 5, 4, 5, 1, 44, 3, 4, 1, 3, 2, 4, 4, 47, 48, 4, 4, 44, 1, 4, 5, 4, 45,
      2, 4, 5, 44, 1, 5, 5, 1, 4, 44, 1, 1, 1, 5, 2, 0, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_GetS1TTWParams,
    #[4, 4, 47, 44, 2, 38, 38, 44, 38, 1, 38, 44, 38, 44, 38, 44]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_HaveHPDExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_HaveS1TG,
    #[38, 38, 44, 38, 44, 38, 44]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_MaxTxSZ,
    #[4, 44, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_PAMax,
    #[4, 44, 4, 52, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_PhysicalAddressSize,
    #[2, 4, 4, 47, 48, 2, 2, 4, 4, 44, 4, 1, 1, 4, 5, 4, 5, 4, 44, 1, 1, 5, 4, 44, 2, 1, 4, 44,
      5, 4, 44, 2, 1, 4, 44, 2, 1, 44, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1DCacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1DecodeTG0,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1DecodeTG1,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1E0POEnabled,
    #[4, 52, 4, 44, 5, 1, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 44, 5, 4, 45,
      1, 1, 38, 4, 44, 4, 1, 5, 4, 45, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1EPD,
    #[4, 52, 2, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 5, 4, 45, 1, 4, 45, 1, 38,
      5, 4, 45, 1, 4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 44, 4, 1, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 1, 3, 4, 4, 45, 4, 45, 1, 3]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1ICacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1MinTxSZ,
    #[4, 4, 44, 1, 5, 1, 4, 4, 44, 4, 1, 1, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTBR,
    #[2, 38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 44, 1, 38, 5, 4, 44, 1, 4, 45, 1, 38, 5, 4, 44,
      1, 4, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTWParamsEL10,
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
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTWParamsEL2,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2,
      4, 45, 2, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 5, 44, 1, 4, 5, 4, 45, 4, 45, 2, 2, 1, 2, 1, 4, 4, 44, 5,
      44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4,
      4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1,
      4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 5, 4, 45, 2, 1, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTWParamsEL20,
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
  (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTWParamsEL3,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2, 4, 45, 2, 4,
      4, 44, 4, 1, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 44, 1, 4, 5,
      4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2,
      4, 5, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4,
      44, 4, 5, 4, 45, 1, 1, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.AltPARTIDspace,
    #[38, 38, 4, 52, 1, 38, 4, 52, 4, 44, 5, 4, 44, 2, 1, 1, 38, 4, 52, 44, 38, 4, 52, 5, 1, 44]),
  (AdvanceITAuto.ArmFull.Functions.AltPIdRealm,
    #[2, 2, 5, 4, 44, 5, 4, 44, 2, 1, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 4, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.AltPIdSecure,
    #[2, 4, 44, 2, 5, 5, 4, 44, 5, 4, 44, 2, 1, 4, 44, 2, 1, 4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 2,
      1, 5, 5, 4, 44, 2, 1, 4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 2, 1, 5, 4, 44, 2, 1, 4, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.BadMode,
    #[4, 4, 47, 48, 2, 4, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 1, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.BranchRecordAllowed,
    #[4, 44, 5, 1, 4, 45, 5, 1, 4, 5, 44, 1, 5, 4, 45, 4, 45, 1, 4, 4, 44, 5, 4, 45, 4, 1, 5, 1,
      4, 44, 4, 1, 5, 4, 45, 1, 1, 1, 5, 1, 2, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 4, 44, 5, 4,
      45, 1, 1, 5, 4, 45, 1, 4, 45, 1, 4, 47, 48]),
  (AdvanceITAuto.ArmFull.Functions.C27bSelect,
    #[39, 2, 20, 2, 2, 2, 20, 35, 2, 2, 2, 23, 2, 23, 2, 20, 29, 52, 20, 20, 29, 47, 30, 29, 54,
      2, 20, 2, 2, 2, 20, 35, 2, 2, 21, 20, 21, 20, 40, 23, 2, 23, 2, 23, 20, 23, 2, 23, 2, 23,
      20, 29, 44, 23]),
  (AdvanceITAuto.ArmFull.Functions.C27bSimpleAllowed,
    #[5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 5, 5, 5, 4, 44, 1, 1, 1, 5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.C27cEnsureDebugConfig,
    #[4, 4, 44, 5, 4, 44, 1, 1, 2, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 2,
      0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 4, 52, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4,
      45, 1, 1, 52, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4,
      4, 47, 10, 54, 43, 3, 3]),
  (AdvanceITAuto.ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickBASEOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickBPNOTCTXCMP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickBPNOTIMPL,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickDATAOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickDEVICETAGSTORE,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickDEVPAGE2,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickINSTRDEVICE,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickLDPOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickLS64UNSUPPORTED,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickMOPSOVERLAP31,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickNVNV1,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickRESBPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickRESTnSZ,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickRESWPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickS2RESMEMATTR,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickSMD,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickShareability,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickVMSR,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickWBOVERLAPLD,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.C47PickWBOVERLAPST,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceITAuto.ArmFull.Functions.ConstrainUnpredictable,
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
  (AdvanceITAuto.ArmFull.Functions.ConstrainUnpredictableBits,
    #[2, 5, 4, 52, 2, 4, 2, 2, 2, 4, 36, 2, 2, 4, 5, 44, 1, 2, 4, 1, 2, 1, 2, 1, 4, 44, 4, 4, 47,
      44, 1, 4, 4, 47, 44, 4, 4, 47, 10, 48, 1]),
  (AdvanceITAuto.ArmFull.Functions.CreateAccDescIFetch,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.CurrentSecurityState,
    #[4, 45, 44]),
  (AdvanceITAuto.ArmFull.Functions.DBGOSDLR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.DBGPRCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.DefaultMPAMinfo,
    #[4, 4, 47, 44, 2, 2, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.DoubleLockStatus,
    #[4, 44, 5, 1, 4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 4,
      45, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3]),
  (AdvanceITAuto.ArmFull.Functions.EDECCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.EDSCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.EL2Enabled,
    #[4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 4, 44, 1, 3, 1]),
  (AdvanceITAuto.ArmFull.Functions.ELFromM32,
    #[4, 4, 47, 48, 4, 44, 2, 4, 44, 4, 44, 2, 2, 4, 5, 2, 1, 5, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4,
      44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3,
      2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4,
      44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45,
      1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 38, 38, 1, 38, 38, 4, 2, 0, 5, 4, 44, 1, 1, 5,
      4, 44, 3, 4, 1, 3, 4, 5, 1, 4, 2, 0, 1, 5, 4, 44, 3, 4, 1, 3, 2, 1, 4, 5, 44, 1, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.ELIsInHost,
    #[4, 4, 44, 4, 1, 5, 1, 44, 5, 1, 2, 5, 1, 5, 4, 44, 5, 4, 45, 1, 1, 5, 1, 5, 4, 44, 5, 4,
      45, 4, 45, 1, 1, 4, 44, 4, 47, 48]),
  (AdvanceITAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 47, 48, 4, 4, 47, 48, 4, 44, 38, 38, 2, 2, 4, 52, 1]),
  (AdvanceITAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 44, 5, 1, 5, 1, 4, 44, 5, 1, 4, 44, 2, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 2, 0, 5, 1,
      4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3, 3, 4, 1, 3, 4, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1,
      1, 5, 4, 4, 4, 44, 5, 4, 45, 4, 45, 1, 1, 1, 3, 4, 1, 3, 5, 4, 5, 1, 4, 44, 5, 4, 45, 1, 1,
      3, 4, 1, 3, 4, 5, 4, 45, 5, 4, 45, 2, 1, 2, 1, 2, 1, 38, 38, 4, 5, 44, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 44, 44]),
  (AdvanceITAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 44, 5, 1, 4, 44, 5, 1, 4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.EffectiveSCR_EL3_NSE,
    #[4, 44, 5, 1, 4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.ExternalInvasiveDebugEnabled,
    #[4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.ExternalRootInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 44, 3, 4, 1, 3, 5, 4, 4, 44, 4, 1, 5,
      1, 44, 3, 4, 1, 3]),
  (AdvanceITAuto.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled,
    #[4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.GenMPAMatEL,
    #[39, 20, 20, 29, 47, 29, 48, 2, 20, 29, 44, 2, 2, 2, 20, 21, 20, 29, 44, 23, 23, 21, 29, 44,
      20, 29, 44, 20, 21, 20, 29, 45, 20, 29, 44, 38, 38, 2, 2, 23, 2, 2, 23, 38, 38, 20, 38, 38,
      2, 23, 38, 2, 23, 38, 20, 20, 29, 44, 2, 0, 21, 20, 29, 44, 21, 23, 29, 44, 23, 21, 20, 20,
      29, 45, 23, 3, 20, 23, 3, 2, 23, 38, 20, 20, 29, 44, 2, 0, 21, 20, 29, 44, 21, 23, 29, 44,
      23, 21, 20, 20, 29, 45, 23, 3, 20, 23, 3, 2, 23, 38, 20, 20, 29, 44, 21, 23, 29, 44, 2, 23,
      38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38,
      2, 23, 21, 29, 44, 20, 20, 29, 44, 21, 20, 29, 45, 23, 23, 20, 21, 29, 44, 23, 20, 20, 29,
      44, 21, 20, 29, 45, 23, 23, 20, 21, 20, 20, 29, 44, 20, 23, 23, 2, 23, 23, 20, 20, 29, 44,
      2, 0, 21, 20, 29, 45, 23, 23, 21, 20, 23, 3, 20, 29, 44, 3, 2, 0, 20, 29, 44, 21, 29, 44,
      29, 44, 21, 20, 20, 20, 29, 44, 20, 23, 23, 21, 20, 29, 44, 40, 23, 3, 3]),
  (AdvanceITAuto.ArmFull.Functions.GenMPAMcurEL,
    #[4, 45, 44]),
  (AdvanceITAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint,
    #[4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3]),
  (AdvanceITAuto.ArmFull.Functions.Halted,
    #[4, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.HaltingAllowed,
    #[4, 4, 44, 5, 1, 44, 5, 1, 4, 44, 38, 38, 44, 38, 44, 38, 44, 38, 44]),
  (AdvanceITAuto.ArmFull.Functions.HasArchVersion,
    #[38, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45,
      38, 45, 38, 45, 38, 45, 38, 45]),
  (AdvanceITAuto.ArmFull.Functions.Have128BitDescriptorExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.Have52BitIPAAndPASpaceExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.Have52BitPAExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.Have52BitVAExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.Have56BitPAExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.Have56BitVAExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveAArch32,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 44, 5, 44, 5, 44, 44]),
  (AdvanceITAuto.ArmFull.Functions.HaveAArch64,
    #[4, 44, 2, 0, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 4, 1, 3, 4, 44, 3]),
  (AdvanceITAuto.ArmFull.Functions.HaveAIEExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveAccessFlagUpdateExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveBRBEv1p1,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveBlockBBM,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveDirtyBitModifierExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveDoubleLock,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveE0PDExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveECVExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveEL,
    #[5, 1, 5, 4, 44, 5, 1, 44, 4, 44, 5, 1, 44]),
  (AdvanceITAuto.ArmFull.Functions.HaveFeatCMOW,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveFeatHCX,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveFeatMEC,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveFeatSCTLR2,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveFeatTCR2,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveFeatXS,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveMPAMv0p1Ext,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveMPAMv1p1Ext,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveMTE2Ext,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveMTE4Ext,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveMTEAsymFaultExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HavePACExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HavePAN3Ext,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveRME,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveS1PIExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveS1POExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveSME,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveSVE,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveSecureState,
    #[4, 44, 5, 44, 4, 4, 44, 5, 4, 44, 1, 1, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.HaveSmallTranslationTableExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveStatisticalProfiling,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveTHExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveTME,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HaveVirtHostExt,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.Havev8p9Debug,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.HighestEL,
    #[4, 44, 5, 1, 4, 44, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.ImpDefBits,
    #[5, 4, 52, 4, 44, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4, 45, 1, 5, 4,
      52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4,
      45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 45, 5, 4, 52, 1, 1, 5, 4, 52, 4, 45,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 1,
      5, 1, 4, 50, 50]),
  (AdvanceITAuto.ArmFull.Functions.ImpDefBool,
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
  (AdvanceITAuto.ArmFull.Functions.ImpDefInt,
    #[5, 44, 5, 44, 5, 45, 5, 44, 5, 45, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5,
      45, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 1, 5, 1, 4, 50, 50]),
  (AdvanceITAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.IsHCRXEL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (AdvanceITAuto.ArmFull.Functions.IsSCTLR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (AdvanceITAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 44, 5, 4, 44, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1, 5, 1, 44]),
  (AdvanceITAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 44, 5, 44, 1, 5, 4, 44, 5, 4, 4, 44, 4, 1, 5, 4, 45, 1, 1, 2, 1, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.IsTCR2EL1Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 45, 1, 1,
      2, 1]),
  (AdvanceITAuto.ArmFull.Functions.IsTCR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (AdvanceITAuto.ArmFull.Functions.MAP_vPARTID,
    #[4, 4, 47, 48, 4, 4, 47, 48, 2, 4, 45, 2, 2, 2, 2, 4, 52, 4, 45, 4, 5, 4, 44, 2, 2, 1, 4,
      45, 5, 4, 45, 2, 2, 1, 2, 2, 1, 38, 38, 4, 45, 2, 2, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.MPAM1_EL1_read,
    #[4, 45, 4, 44, 5, 4, 44, 2, 1, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.MPAM3_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.MPAMisEnabled,
    #[4, 44, 2, 5, 4, 44, 1, 5, 4, 45, 1, 5, 4, 44, 1, 4, 47, 48]),
  (AdvanceITAuto.ArmFull.Functions.MPAMisVirtual,
    #[4, 45, 4, 1, 2, 0, 5, 2, 0, 2, 0, 5, 1, 5, 4, 45, 1, 1, 5, 4, 4, 45, 4, 1, 5, 1, 4, 45, 1,
      3, 4, 1, 3, 5, 4, 4, 45, 1, 3, 4, 1, 3, 1, 5, 4, 44, 3, 4, 1, 3]),
  (AdvanceITAuto.ArmFull.Functions.NewAccDesc,
    #[4, 4, 47, 44, 2, 4, 45, 2, 4, 45, 4, 44, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
      2, 2, 2, 2, 2, 2, 2, 4, 44, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.PhysicalCountInt,
    #[4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.ProfilingBufferEnabled,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 44, 5, 1, 4, 44, 38, 38, 2, 2, 4, 4, 47, 48, 4, 44, 4, 5, 4,
      45, 4, 44, 2, 1, 4, 45, 2, 1, 4, 4, 47, 48, 2, 4, 44, 4, 1, 4, 1, 2, 0, 5, 4, 45, 1, 1, 5,
      4, 4, 45, 1, 3, 4, 1, 3]),
  (AdvanceITAuto.ArmFull.Functions.ProfilingBufferOwner,
    #[4, 4, 47, 44, 4, 44, 4, 5, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 4, 45, 2, 4, 5, 1, 4, 44, 4,
      1, 1, 5, 4, 44, 38, 38, 1, 1, 4, 45, 2, 1, 2, 2, 1, 4, 44, 2, 1, 4, 4, 47, 48, 4, 4, 44, 5,
      5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR,
    #[2, 5, 4, 5, 44, 1, 1, 5, 1, 38, 60, 9, 61, 37, 37, 4, 5, 44, 1, 1, 9, 61, 37, 37, 4, 5, 44,
      1, 1, 9, 61, 37, 37, 4, 5, 44, 1, 1, 0, 1]),
  (AdvanceITAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 44, 4, 52, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 2, 1, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.SDER32_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.SecurityStateAtEL,
    #[39, 20, 20, 29, 47, 29, 48, 20, 29, 44, 2, 0, 20, 29, 44, 21, 20, 29, 44, 2, 23, 21, 23,
      20, 21, 23, 29, 44, 20, 29, 52, 20, 29, 44, 21, 20, 29, 45, 2, 23, 20, 29, 45, 2, 23, 21,
      20, 21, 40, 20, 29, 45, 20, 29, 44, 2, 38, 60, 22, 61, 37, 37, 20, 29, 44, 21, 40, 29, 44,
      22, 61, 37, 37, 40, 22, 61, 37, 37, 40, 0, 29, 44, 3, 3]),
  (AdvanceITAuto.ArmFull.Functions.StatisticalProfilingEnabled,
    #[4, 45, 44]),
  (AdvanceITAuto.ArmFull.Functions.StatisticalProfilingEnabled__1,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 4, 44, 4, 1, 2, 0, 5, 1, 4, 44, 1, 5, 4, 1, 3, 4, 44, 3, 5,
      1, 4, 4, 44, 5, 4, 45, 1, 1, 4, 44, 38, 38, 2, 2, 4, 5, 1, 4, 44, 1, 5, 1, 4, 4, 47, 48, 2,
      4, 5, 4, 44, 1, 5, 4, 45, 2, 1, 5, 4, 45, 2, 1, 5, 5, 4, 45, 1, 4, 45, 1, 1, 1]),
  (AdvanceITAuto.ArmFull.Functions.TTBR0_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.TTBR0_EL2_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.TTBR0_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (AdvanceITAuto.ArmFull.Functions.TTBR1_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.TTBR1_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (AdvanceITAuto.ArmFull.Functions.TranslationRegime,
    #[5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 1, 5, 4, 4, 44, 4, 1, 5, 44, 1, 5, 1, 4, 44, 2, 1, 4,
      44, 4, 47, 44]),
  (AdvanceITAuto.ArmFull.Functions.Unreachable,
    #[4, 50, 50]),
  (AdvanceITAuto.ArmFull.Functions.UsePrimarySpaceEL10,
    #[4, 44, 5, 4, 44, 1, 4, 44, 4, 1, 2, 0, 5, 1, 4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3]),
  (AdvanceITAuto.ArmFull.Functions.UsePrimarySpaceEL2,
    #[4, 44, 5, 4, 44, 1, 4, 44, 4, 1, 5, 1, 4, 45, 1]),
  (AdvanceITAuto.ArmFull.Functions.UsingAArch32,
    #[4, 45, 2, 4, 44, 2, 0, 4, 44, 2, 0, 1, 5, 4, 52, 3, 3, 5, 4, 52, 3, 3]),
  (AdvanceITAuto.ArmFull.Functions.__IMPDEF_bits,
    #[10, 44]),
  (AdvanceITAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.__IMPDEF_integer,
    #[44]),
  (AdvanceITAuto.ArmFull.Functions.__UNKNOWN_PARTIDtype,
    #[4, 47, 48]),
  (AdvanceITAuto.ArmFull.Functions.__UNKNOWN_PMGtype,
    #[4, 47, 48]),
  (AdvanceITAuto.ArmFull.Functions.__UNKNOWN_bits,
    #[4, 47, 10, 48]),
  (AdvanceITAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 47, 48]),
  (AdvanceITAuto.ArmFull.Functions.__UNKNOWN_integer,
    #[4, 47, 48]),
  (AdvanceITAuto.ArmFull.Functions.genMPAM,
    #[4, 4, 47, 44, 4, 4, 47, 48, 4, 4, 47, 48, 4, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 45, 1, 3,
      4, 1, 3, 5, 4, 44, 3, 4, 1, 3, 2, 4, 44, 38, 38, 2, 2, 4, 44, 2, 2, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.genPARTID,
    #[4, 44, 4, 45, 2, 5, 1, 4, 44, 5, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.genPMG,
    #[4, 45, 2, 5, 1, 4, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.getMPAM_PARTID,
    #[4, 4, 47, 48, 4, 44, 5, 4, 45, 2, 1, 5, 38, 60, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37,
      5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 4, 45, 2, 1, 0, 44, 38, 60, 9,
      61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61,
      37, 37, 4, 45, 2, 1, 0, 44]),
  (AdvanceITAuto.ArmFull.Functions.getMPAM_PMG,
    #[4, 4, 47, 48, 4, 44, 5, 4, 45, 2, 1, 5, 38, 60, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37,
      5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 4, 45, 2, 1, 0, 44, 38, 60, 9,
      61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61,
      37, 37, 4, 45, 2, 1, 0, 44]),
  (AdvanceITAuto.ArmFull.Functions.getNumBreakpoints,
    #[4, 44, 45]),
  (AdvanceITAuto.ArmFull.Functions.getNumCtxBreakpoints,
    #[4, 44, 45]),
  (AdvanceITAuto.ArmFull.Functions.getNumWatchpoints,
    #[4, 44, 45]),
  (AdvanceITAuto.ArmFull.Functions.mapvpmw,
    #[4, 4, 47, 48, 2, 4, 38, 60, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61,
      37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 0,
      2, 1, 51, 2, 2, 1]),
  (AdvanceITAuto.ArmFull.Functions.undefined_AccessDescriptor,
    #[4, 44, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48,
      4, 44, 4, 44, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.undefined_AccessType,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_CacheOp,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_CacheOpScope,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_CacheType,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_Constraint,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_MAIRType,
    #[48]),
  (AdvanceITAuto.ArmFull.Functions.undefined_MPAMinfo,
    #[4, 44, 4, 48, 4, 48, 1]),
  (AdvanceITAuto.ArmFull.Functions.undefined_MemAtomicOp,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_PARTIDspaceType,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_Regime,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_S1PIRType,
    #[48]),
  (AdvanceITAuto.ArmFull.Functions.undefined_S1TTWParams,
    #[4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 44, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 44, 1]),
  (AdvanceITAuto.ArmFull.Functions.undefined_SecurityState,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_TGx,
    #[53]),
  (AdvanceITAuto.ArmFull.Functions.undefined_TTBR0_Type,
    #[48]),
  (AdvanceITAuto.ArmFull.Functions.undefined_TTBR1_Type,
    #[48]),
  (AdvanceITAuto.ArmFull.Functions.undefined_VARange,
    #[53])]

#replay_table wk_AdvanceSSKeep [
  (AdvanceSSAuto.ArmFull.Functions.AArch64_BlockBBMSupportLevel,
    #[4, 44, 5, 44, 44]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_BlocknTFaults,
    #[4, 44, 5, 1, 4, 5, 4, 52, 1, 4, 52, 1, 4, 44, 4, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions,
    #[4, 44, 4, 45, 4, 45, 44]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom,
    #[4, 4, 45, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 1, 4, 4, 44, 2, 0, 5, 4, 45, 4, 1,
      5, 1, 4, 45, 1, 1, 5, 4, 5, 1, 44, 3, 4, 1, 3, 2, 4, 4, 47, 48, 4, 4, 44, 1, 4, 5, 4, 45,
      2, 4, 5, 44, 1, 5, 5, 1, 4, 44, 1, 1, 1, 5, 2, 0, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_GetS1TTWParams,
    #[4, 4, 47, 44, 2, 38, 38, 44, 38, 1, 38, 44, 38, 44, 38, 44]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_HaveHPDExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_HaveS1TG,
    #[38, 38, 44, 38, 44, 38, 44]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_MaxTxSZ,
    #[4, 44, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_PAMax,
    #[4, 44, 4, 52, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_PhysicalAddressSize,
    #[2, 4, 4, 47, 48, 2, 2, 4, 4, 44, 4, 1, 1, 4, 5, 4, 5, 4, 44, 1, 1, 5, 4, 44, 2, 1, 4, 44,
      5, 4, 44, 2, 1, 4, 44, 2, 1, 44, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1DCacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1DecodeTG0,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1DecodeTG1,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1E0POEnabled,
    #[4, 52, 4, 44, 5, 1, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 44, 5, 4, 45,
      1, 1, 38, 4, 44, 4, 1, 5, 4, 45, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1EPD,
    #[4, 52, 2, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 5, 4, 45, 1, 4, 45, 1, 38,
      5, 4, 45, 1, 4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 44, 4, 1, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 1, 3, 4, 4, 45, 4, 45, 1, 3]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1ICacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1MinTxSZ,
    #[4, 4, 44, 1, 5, 1, 4, 4, 44, 4, 1, 1, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTBR,
    #[2, 38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 44, 1, 38, 5, 4, 44, 1, 4, 45, 1, 38, 5, 4, 44,
      1, 4, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTWParamsEL10,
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
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTWParamsEL2,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2,
      4, 45, 2, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 5, 44, 1, 4, 5, 4, 45, 4, 45, 2, 2, 1, 2, 1, 4, 4, 44, 5,
      44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4,
      4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1,
      4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 5, 4, 45, 2, 1, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTWParamsEL20,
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
  (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTWParamsEL3,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2, 4, 45, 2, 4,
      4, 44, 4, 1, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 44, 1, 4, 5,
      4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2,
      4, 5, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4,
      44, 4, 5, 4, 45, 1, 1, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AltPARTIDspace,
    #[38, 38, 4, 52, 1, 38, 4, 52, 4, 44, 5, 4, 44, 2, 1, 1, 38, 4, 52, 44, 38, 4, 52, 5, 1, 44]),
  (AdvanceSSAuto.ArmFull.Functions.AltPIdRealm,
    #[2, 2, 5, 4, 44, 5, 4, 44, 2, 1, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 4, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.AltPIdSecure,
    #[2, 4, 44, 2, 5, 5, 4, 44, 5, 4, 44, 2, 1, 4, 44, 2, 1, 4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 2,
      1, 5, 5, 4, 44, 2, 1, 4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 2, 1, 5, 4, 44, 2, 1, 4, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.BadMode,
    #[4, 4, 47, 48, 2, 4, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 1, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.BranchRecordAllowed,
    #[4, 44, 5, 1, 4, 45, 5, 1, 4, 5, 44, 1, 5, 4, 45, 4, 45, 1, 4, 4, 44, 5, 4, 45, 4, 1, 5, 1,
      4, 44, 4, 1, 5, 4, 45, 1, 1, 1, 5, 1, 2, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 4, 44, 5, 4,
      45, 1, 1, 5, 4, 45, 1, 4, 45, 1, 4, 47, 48]),
  (AdvanceSSAuto.ArmFull.Functions.C27bSelect,
    #[39, 2, 20, 2, 2, 2, 20, 35, 2, 2, 2, 23, 2, 23, 2, 20, 29, 52, 20, 20, 29, 47, 30, 29, 54,
      2, 20, 2, 2, 2, 20, 35, 2, 2, 21, 20, 21, 20, 40, 23, 2, 23, 2, 23, 20, 23, 2, 23, 2, 23,
      20, 29, 44, 23]),
  (AdvanceSSAuto.ArmFull.Functions.C27bSimpleAllowed,
    #[5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 5, 5, 5, 4, 44, 1, 1, 1, 5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C27cEnsureDebugConfig,
    #[4, 4, 44, 5, 4, 44, 1, 1, 2, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 2,
      0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 4, 52, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4,
      45, 1, 1, 52, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4,
      4, 47, 10, 54, 43, 3, 3]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickBASEOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickBPNOTCTXCMP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickBPNOTIMPL,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickDATAOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickDEVICETAGSTORE,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickDEVPAGE2,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickINSTRDEVICE,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickLDPOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickLS64UNSUPPORTED,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickMOPSOVERLAP31,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickNVNV1,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickRESBPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickRESTnSZ,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickRESWPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickS2RESMEMATTR,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickSMD,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickShareability,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickVMSR,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickWBOVERLAPLD,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.C47PickWBOVERLAPST,
    #[4, 4, 47, 10, 54, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ConstrainUnpredictable,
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
  (AdvanceSSAuto.ArmFull.Functions.ConstrainUnpredictableBits,
    #[2, 5, 4, 52, 2, 4, 2, 2, 2, 4, 36, 2, 2, 4, 5, 44, 1, 2, 4, 1, 2, 1, 2, 1, 4, 44, 4, 4, 47,
      44, 1, 4, 4, 47, 44, 4, 4, 47, 10, 48, 1]),
  (AdvanceSSAuto.ArmFull.Functions.CreateAccDescIFetch,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.CurrentSecurityState,
    #[4, 45, 44]),
  (AdvanceSSAuto.ArmFull.Functions.DBGOSDLR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.DBGPRCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.DefaultMPAMinfo,
    #[4, 4, 47, 44, 2, 2, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.DoubleLockStatus,
    #[4, 44, 5, 1, 4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 4,
      45, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3]),
  (AdvanceSSAuto.ArmFull.Functions.EDECCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.EDSCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.EL2Enabled,
    #[4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 4, 44, 1, 3, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ELFromM32,
    #[4, 4, 47, 48, 4, 44, 2, 4, 44, 4, 44, 2, 2, 4, 5, 2, 1, 5, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4,
      44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3,
      2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4,
      44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45,
      1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 38, 38, 1, 38, 38, 4, 2, 0, 5, 4, 44, 1, 1, 5,
      4, 44, 3, 4, 1, 3, 4, 5, 1, 4, 2, 0, 1, 5, 4, 44, 3, 4, 1, 3, 2, 1, 4, 5, 44, 1, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ELIsInHost,
    #[4, 4, 44, 4, 1, 5, 1, 44, 5, 1, 2, 5, 1, 5, 4, 44, 5, 4, 45, 1, 1, 5, 1, 5, 4, 44, 5, 4,
      45, 4, 45, 1, 1, 4, 44, 4, 47, 48]),
  (AdvanceSSAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 47, 48, 4, 4, 47, 48, 4, 44, 38, 38, 2, 2, 4, 52, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 44, 5, 1, 5, 1, 4, 44, 5, 1, 4, 44, 2, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 2, 0, 5, 1,
      4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3, 3, 4, 1, 3, 4, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1,
      1, 5, 4, 4, 4, 44, 5, 4, 45, 4, 45, 1, 1, 1, 3, 4, 1, 3, 5, 4, 5, 1, 4, 44, 5, 4, 45, 1, 1,
      3, 4, 1, 3, 4, 5, 4, 45, 5, 4, 45, 2, 1, 2, 1, 2, 1, 38, 38, 4, 5, 44, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 44, 44]),
  (AdvanceSSAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 44, 5, 1, 4, 44, 5, 1, 4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.EffectiveSCR_EL3_NSE,
    #[4, 44, 5, 1, 4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ExternalInvasiveDebugEnabled,
    #[4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ExternalRootInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 44, 3, 4, 1, 3, 5, 4, 4, 44, 4, 1, 5,
      1, 44, 3, 4, 1, 3]),
  (AdvanceSSAuto.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled,
    #[4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.GenMPAMatEL,
    #[39, 20, 20, 29, 47, 29, 48, 2, 20, 29, 44, 2, 2, 2, 20, 21, 20, 29, 44, 23, 23, 21, 29, 44,
      20, 29, 44, 20, 21, 20, 29, 45, 20, 29, 44, 38, 38, 2, 2, 23, 2, 2, 23, 38, 38, 20, 38, 38,
      2, 23, 38, 2, 23, 38, 20, 20, 29, 44, 2, 0, 21, 20, 29, 44, 21, 23, 29, 44, 23, 21, 20, 20,
      29, 45, 23, 3, 20, 23, 3, 2, 23, 38, 20, 20, 29, 44, 2, 0, 21, 20, 29, 44, 21, 23, 29, 44,
      23, 21, 20, 20, 29, 45, 23, 3, 20, 23, 3, 2, 23, 38, 20, 20, 29, 44, 21, 23, 29, 44, 2, 23,
      38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38, 2, 23, 38,
      2, 23, 21, 29, 44, 20, 20, 29, 44, 21, 20, 29, 45, 23, 23, 20, 21, 29, 44, 23, 20, 20, 29,
      44, 21, 20, 29, 45, 23, 23, 20, 21, 20, 20, 29, 44, 20, 23, 23, 2, 23, 23, 20, 20, 29, 44,
      2, 0, 21, 20, 29, 45, 23, 23, 21, 20, 23, 3, 20, 29, 44, 3, 2, 0, 20, 29, 44, 21, 29, 44,
      29, 44, 21, 20, 20, 20, 29, 44, 20, 23, 23, 21, 20, 29, 44, 40, 23, 3, 3]),
  (AdvanceSSAuto.ArmFull.Functions.GenMPAMcurEL,
    #[4, 45, 44]),
  (AdvanceSSAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint,
    #[4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3]),
  (AdvanceSSAuto.ArmFull.Functions.Halted,
    #[4, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.HaltingAllowed,
    #[4, 4, 44, 5, 1, 44, 5, 1, 4, 44, 38, 38, 44, 38, 44, 38, 44, 38, 44]),
  (AdvanceSSAuto.ArmFull.Functions.HasArchVersion,
    #[38, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45,
      38, 45, 38, 45, 38, 45, 38, 45]),
  (AdvanceSSAuto.ArmFull.Functions.Have128BitDescriptorExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.Have52BitIPAAndPASpaceExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.Have52BitPAExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.Have52BitVAExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.Have56BitPAExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.Have56BitVAExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveAArch32,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 44, 5, 44, 5, 44, 44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveAArch64,
    #[4, 44, 2, 0, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 4, 1, 3, 4, 44, 3]),
  (AdvanceSSAuto.ArmFull.Functions.HaveAIEExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveAccessFlagUpdateExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveBRBEv1p1,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveBlockBBM,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveDirtyBitModifierExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveDoubleLock,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveE0PDExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveECVExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveEL,
    #[5, 1, 5, 4, 44, 5, 1, 44, 4, 44, 5, 1, 44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveFeatCMOW,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveFeatHCX,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveFeatMEC,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveFeatSCTLR2,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveFeatTCR2,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveFeatXS,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveMPAMv0p1Ext,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveMPAMv1p1Ext,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveMTE2Ext,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveMTE4Ext,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveMTEAsymFaultExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HavePACExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HavePAN3Ext,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveRME,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveS1PIExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveS1POExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveSME,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveSVE,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveSecureState,
    #[4, 44, 5, 44, 4, 4, 44, 5, 4, 44, 1, 1, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.HaveSmallTranslationTableExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveStatisticalProfiling,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveTHExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveTME,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HaveVirtHostExt,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.Havev8p9Debug,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.HighestEL,
    #[4, 44, 5, 1, 4, 44, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ImpDefBits,
    #[5, 4, 52, 4, 44, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4, 45, 1, 5, 4,
      52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4,
      45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 45, 5, 4, 52, 1, 1, 5, 4, 52, 4, 45,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 1,
      5, 1, 4, 50, 50]),
  (AdvanceSSAuto.ArmFull.Functions.ImpDefBool,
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
  (AdvanceSSAuto.ArmFull.Functions.ImpDefInt,
    #[5, 44, 5, 44, 5, 45, 5, 44, 5, 45, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5,
      45, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 1, 5, 1, 4, 50, 50]),
  (AdvanceSSAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.IsHCRXEL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (AdvanceSSAuto.ArmFull.Functions.IsSCTLR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (AdvanceSSAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 44, 5, 4, 44, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1, 5, 1, 44]),
  (AdvanceSSAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 44, 5, 44, 1, 5, 4, 44, 5, 4, 4, 44, 4, 1, 5, 4, 45, 1, 1, 2, 1, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.IsTCR2EL1Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 45, 1, 1,
      2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.IsTCR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (AdvanceSSAuto.ArmFull.Functions.MAP_vPARTID,
    #[4, 4, 47, 48, 4, 4, 47, 48, 2, 4, 45, 2, 2, 2, 2, 4, 52, 4, 45, 4, 5, 4, 44, 2, 2, 1, 4,
      45, 5, 4, 45, 2, 2, 1, 2, 2, 1, 38, 38, 4, 45, 2, 2, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.MPAM1_EL1_read,
    #[4, 45, 4, 44, 5, 4, 44, 2, 1, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.MPAM3_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.MPAMisEnabled,
    #[4, 44, 2, 5, 4, 44, 1, 5, 4, 45, 1, 5, 4, 44, 1, 4, 47, 48]),
  (AdvanceSSAuto.ArmFull.Functions.MPAMisVirtual,
    #[4, 45, 4, 1, 2, 0, 5, 2, 0, 2, 0, 5, 1, 5, 4, 45, 1, 1, 5, 4, 4, 45, 4, 1, 5, 1, 4, 45, 1,
      3, 4, 1, 3, 5, 4, 4, 45, 1, 3, 4, 1, 3, 1, 5, 4, 44, 3, 4, 1, 3]),
  (AdvanceSSAuto.ArmFull.Functions.NewAccDesc,
    #[4, 4, 47, 44, 2, 4, 45, 2, 4, 45, 4, 44, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
      2, 2, 2, 2, 2, 2, 2, 4, 44, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.PhysicalCountInt,
    #[4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.ProfilingBufferEnabled,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 44, 5, 1, 4, 44, 38, 38, 2, 2, 4, 4, 47, 48, 4, 44, 4, 5, 4,
      45, 4, 44, 2, 1, 4, 45, 2, 1, 4, 4, 47, 48, 2, 4, 44, 4, 1, 4, 1, 2, 0, 5, 4, 45, 1, 1, 5,
      4, 4, 45, 1, 3, 4, 1, 3]),
  (AdvanceSSAuto.ArmFull.Functions.ProfilingBufferOwner,
    #[4, 4, 47, 44, 4, 44, 4, 5, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 4, 45, 2, 4, 5, 1, 4, 44, 4,
      1, 1, 5, 4, 44, 38, 38, 1, 1, 4, 45, 2, 1, 2, 2, 1, 4, 44, 2, 1, 4, 4, 47, 48, 4, 4, 44, 5,
      5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR,
    #[2, 5, 4, 5, 44, 1, 1, 5, 1, 38, 60, 9, 61, 37, 37, 4, 5, 44, 1, 1, 9, 61, 37, 37, 4, 5, 44,
      1, 1, 9, 61, 37, 37, 4, 5, 44, 1, 1, 0, 1]),
  (AdvanceSSAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 44, 4, 52, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 2, 1, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.SDER32_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.SecurityStateAtEL,
    #[39, 20, 20, 29, 47, 29, 48, 20, 29, 44, 2, 0, 20, 29, 44, 21, 20, 29, 44, 2, 23, 21, 23,
      20, 21, 23, 29, 44, 20, 29, 52, 20, 29, 44, 21, 20, 29, 45, 2, 23, 20, 29, 45, 2, 23, 21,
      20, 21, 40, 20, 29, 45, 20, 29, 44, 2, 38, 60, 22, 61, 37, 37, 20, 29, 44, 21, 40, 29, 44,
      22, 61, 37, 37, 40, 22, 61, 37, 37, 40, 0, 29, 44, 3, 3]),
  (AdvanceSSAuto.ArmFull.Functions.StatisticalProfilingEnabled,
    #[4, 45, 44]),
  (AdvanceSSAuto.ArmFull.Functions.StatisticalProfilingEnabled__1,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 4, 44, 4, 1, 2, 0, 5, 1, 4, 44, 1, 5, 4, 1, 3, 4, 44, 3, 5,
      1, 4, 4, 44, 5, 4, 45, 1, 1, 4, 44, 38, 38, 2, 2, 4, 5, 1, 4, 44, 1, 5, 1, 4, 4, 47, 48, 2,
      4, 5, 4, 44, 1, 5, 4, 45, 2, 1, 5, 4, 45, 2, 1, 5, 5, 4, 45, 1, 4, 45, 1, 1, 1]),
  (AdvanceSSAuto.ArmFull.Functions.TTBR0_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.TTBR0_EL2_read,
    #[4, 45, 4, 45, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.TTBR0_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (AdvanceSSAuto.ArmFull.Functions.TTBR1_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.TTBR1_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (AdvanceSSAuto.ArmFull.Functions.TranslationRegime,
    #[5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 1, 5, 4, 4, 44, 4, 1, 5, 44, 1, 5, 1, 4, 44, 2, 1, 4,
      44, 4, 47, 44]),
  (AdvanceSSAuto.ArmFull.Functions.Unreachable,
    #[4, 50, 50]),
  (AdvanceSSAuto.ArmFull.Functions.UsePrimarySpaceEL10,
    #[4, 44, 5, 4, 44, 1, 4, 44, 4, 1, 2, 0, 5, 1, 4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3]),
  (AdvanceSSAuto.ArmFull.Functions.UsePrimarySpaceEL2,
    #[4, 44, 5, 4, 44, 1, 4, 44, 4, 1, 5, 1, 4, 45, 1]),
  (AdvanceSSAuto.ArmFull.Functions.UsingAArch32,
    #[4, 45, 2, 4, 44, 2, 0, 4, 44, 2, 0, 1, 5, 4, 52, 3, 3, 5, 4, 52, 3, 3]),
  (AdvanceSSAuto.ArmFull.Functions.__IMPDEF_bits,
    #[10, 44]),
  (AdvanceSSAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.__IMPDEF_integer,
    #[44]),
  (AdvanceSSAuto.ArmFull.Functions.__UNKNOWN_PARTIDtype,
    #[4, 47, 48]),
  (AdvanceSSAuto.ArmFull.Functions.__UNKNOWN_PMGtype,
    #[4, 47, 48]),
  (AdvanceSSAuto.ArmFull.Functions.__UNKNOWN_bits,
    #[4, 47, 10, 48]),
  (AdvanceSSAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 47, 48]),
  (AdvanceSSAuto.ArmFull.Functions.__UNKNOWN_integer,
    #[4, 47, 48]),
  (AdvanceSSAuto.ArmFull.Functions.genMPAM,
    #[4, 4, 47, 44, 4, 4, 47, 48, 4, 4, 47, 48, 4, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 45, 1, 3,
      4, 1, 3, 5, 4, 44, 3, 4, 1, 3, 2, 4, 44, 38, 38, 2, 2, 4, 44, 2, 2, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.genPARTID,
    #[4, 44, 4, 45, 2, 5, 1, 4, 44, 5, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.genPMG,
    #[4, 45, 2, 5, 1, 4, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.getMPAM_PARTID,
    #[4, 4, 47, 48, 4, 44, 5, 4, 45, 2, 1, 5, 38, 60, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37,
      5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 4, 45, 2, 1, 0, 44, 38, 60, 9,
      61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61,
      37, 37, 4, 45, 2, 1, 0, 44]),
  (AdvanceSSAuto.ArmFull.Functions.getMPAM_PMG,
    #[4, 4, 47, 48, 4, 44, 5, 4, 45, 2, 1, 5, 38, 60, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37,
      5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 4, 45, 2, 1, 0, 44, 38, 60, 9,
      61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61,
      37, 37, 4, 45, 2, 1, 0, 44]),
  (AdvanceSSAuto.ArmFull.Functions.getNumBreakpoints,
    #[4, 44, 45]),
  (AdvanceSSAuto.ArmFull.Functions.getNumCtxBreakpoints,
    #[4, 44, 45]),
  (AdvanceSSAuto.ArmFull.Functions.getNumWatchpoints,
    #[4, 44, 45]),
  (AdvanceSSAuto.ArmFull.Functions.mapvpmw,
    #[4, 4, 47, 48, 2, 4, 38, 60, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61,
      37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 0,
      2, 1, 51, 2, 2, 1]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_AccessDescriptor,
    #[4, 44, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48,
      4, 44, 4, 44, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_AccessType,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_CacheOp,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_CacheOpScope,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_CacheType,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_Constraint,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_MAIRType,
    #[48]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_MPAMinfo,
    #[4, 44, 4, 48, 4, 48, 1]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_MemAtomicOp,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_PARTIDspaceType,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_Regime,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_S1PIRType,
    #[48]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_S1TTWParams,
    #[4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 44, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 44, 1]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_SecurityState,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_TGx,
    #[53]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_TTBR0_Type,
    #[48]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_TTBR1_Type,
    #[48]),
  (AdvanceSSAuto.ArmFull.Functions.undefined_VARange,
    #[53])]

write_keep AdvanceITKeep : Register.ShouldAdvanceIT

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled AdvanceITKeep AdvanceITAuto by
  wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed AdvanceITKeep AdvanceITAuto by
  wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.EDSCR_read AdvanceITKeep AdvanceITAuto by
  wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.EDECCR_read AdvanceITKeep AdvanceITAuto by
  wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.TranslationRegime AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.EL2Enabled AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.HaveRME AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.Have52BitPAExt AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_PAMax AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
#prop_gen ArmFull.Functions.CurrentSecurityState AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto

#prop_gen ArmFull.Functions.CreateAccDescIFetch AdvanceITKeep AdvanceITAuto
    by wk_replay AdvanceITKeep AdvanceITAuto
private theorem cfgAt_AdvanceIT (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceIT b s) va = cfgAt s va := by
  unfold cfgAt
  simp only
      [FetchCongr.runVal_write ((AdvanceITKeep.iff _).1
                                (AdvanceITAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1
         (AdvanceITAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1
         (AdvanceITAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.ShouldAdvanceIT b s).regs =
        Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.ShouldAdvanceIT b s).regs = Register.TCR_EL1.get s.regs
        from rfl,
    show Register.TCR_EL2.get (W Register.ShouldAdvanceIT b s).regs = Register.TCR_EL2.get s.regs
        from rfl]


write_keep AdvanceSSKeep : Register.ShouldAdvanceSS

#prop_gen ArmFull.Functions.TranslationRegime AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.EL2Enabled AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.HaveRME AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.Have52BitPAExt AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_PAMax AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.CurrentSecurityState AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto

#prop_gen ArmFull.Functions.CreateAccDescIFetch AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
private theorem cfgAt_AdvanceSS (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.ShouldAdvanceSS b s) va = cfgAt s va := by
  unfold cfgAt
  simp only
      [FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1
                                (AdvanceSSAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1
         (AdvanceSSAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1
         (AdvanceSSAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.ShouldAdvanceSS b s).regs =
        Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.ShouldAdvanceSS b s).regs = Register.TCR_EL1.get s.regs
        from rfl,
    show Register.TCR_EL2.get (W Register.ShouldAdvanceSS b s).regs = Register.TCR_EL2.get s.regs
        from rfl]


/-- A commuting register write preserves an answer stable under equal observations. -/
theorem answers_write {α τ : Type} {R : RegisterRef Regs τ} {p : SailM α} {a : α}
    (frame : WKeep R p) (s : State) (v : τ) (answer : Debug.Answers p s a) :
    Debug.Answers p (W R v s) a := by
  intro t same
  let u : State := {t with regs := s.regs}
  have hs : Same s u := ⟨rfl, same.2.1, same.2.2.1, same.2.2.2⟩
  have ht : W R v u = t := by
    have hr : t.regs = R.set v s.regs := same.1
    cases t
    simp_all [W, u]
  obtain ⟨u', result, regs, mem, tags, events⟩ := answer u hs
  have eqRun := (wKeep_iff R p).1 frame v u
  rw [ht, result] at eqRun
  refine ⟨W R v u', eqRun, ?_, mem, tags, events⟩
  rw [← ht]
  simp only [W, regs]


private theorem fetchScope_AdvanceIT (s : State) (b : Bool) (h : FetchScope s) :
    FetchScope (W Register.ShouldAdvanceIT b s) := by
  obtain ⟨acc, c, hacc, hs⟩ := h.scope
  refine ⟨⟨h.ready.el0, h.ready.aarch64, h.ready.legal, h.ready.aligned, h.ready.noStep⟩,
    h.softwareStepOff, ⟨acc, c, ?_, ?_⟩⟩
  · simpa only [ifetchAcc, FetchCongr.runVal_write
      ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
  · refine {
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
    · simpa only [cfgAt_AdvanceIT,
        show (W Register.ShouldAdvanceIT b s).regs._PC = s.regs._PC from rfl] using hs.cfg
    · simpa only [FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled _ _))]
            using hs.s1on
    · simpa only [FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.CurrentSecurityState _))]
            using hs.curSS
    · simpa only [FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1
         (AdvanceITAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        FetchCongr.runVal_write
        ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W Register.ShouldAdvanceIT b s).regs = Register.MDSCR_EL1.get
            s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_AdvanceIT (s : State) (b : Bool) (h : StepReady s) :
    StepReady (W Register.ShouldAdvanceIT b s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact answers_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.EDSCR_read _)) s b
      edscr
  · exact answers_write ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.EDECCR_read _)) s
      b h.off.noHalt.edeccr
  · exact answers_write
      ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s b h.off.speOff
  · exact answers_write
      ((AdvanceITKeep.iff _).1 (AdvanceITAuto.ArmFull.Functions.BranchRecordAllowed _))
      s b h.off.brbeOff

#prop_gen ArmFull.Functions.EDSCR_read AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.EDECCR_read AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed AdvanceSSKeep AdvanceSSAuto
    by wk_replay AdvanceSSKeep AdvanceSSAuto
private theorem fetchScope_AdvanceSS (s : State) (b : Bool) (h : FetchScope s) :
    FetchScope (W Register.ShouldAdvanceSS b s) := by
  obtain ⟨acc, c, hacc, hs⟩ := h.scope
  refine ⟨⟨h.ready.el0, h.ready.aarch64, h.ready.legal, h.ready.aligned, h.ready.noStep⟩,
    h.softwareStepOff, ⟨acc, c, ?_, ?_⟩⟩
  · simpa only [ifetchAcc, FetchCongr.runVal_write
      ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
  · refine {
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
    · simpa only [cfgAt_AdvanceSS,
        show (W Register.ShouldAdvanceSS b s).regs._PC = s.regs._PC from rfl] using hs.cfg
    · simpa only [FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled _ _))]
            using hs.s1on
    · simpa only [FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.CurrentSecurityState _))]
            using hs.curSS
    · simpa only [FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1
         (AdvanceSSAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        FetchCongr.runVal_write
        ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W Register.ShouldAdvanceSS b s).regs = Register.MDSCR_EL1.get
            s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_AdvanceSS (s : State) (b : Bool) (h : StepReady s) :
    StepReady (W Register.ShouldAdvanceSS b s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact answers_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.EDSCR_read _)) s b
      edscr
  · exact answers_write ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.EDECCR_read _)) s
      b h.off.noHalt.edeccr
  · exact answers_write
      ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s b h.off.speOff
  · exact answers_write
      ((AdvanceSSKeep.iff _).1 (AdvanceSSAuto.ArmFull.Functions.BranchRecordAllowed _))
      s b h.off.brbeOff

/-- The exact Sail address prelude preserves the architectural and translation premises of a user
    fetch. -/
theorem userFetchAddr_ready {s t : State} {pc : BitVec 64}
    (ready : StepReady s) (scope : FetchScope s) (outcome : userFetchAddr s = .ok pc t) :
    StepReady t ∧ FetchScope t := by
  rw [userFetchAddr_run s ready.user.aarch64] at outcome
  rw [← (EStateM.Result.ok.inj outcome).2]
  change StepReady (W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false s)) ∧
    FetchScope (W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false s))
  exact ⟨stepReady_AdvanceSS _ _ (stepReady_AdvanceIT _ _ ready),
    fetchScope_AdvanceSS _ _ (fetchScope_AdvanceIT _ _ scope)⟩


end IsaWitness.Std.UserView.CycleAddress
end
