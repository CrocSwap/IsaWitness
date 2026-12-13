/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleAddress
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttCuts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Step.CyclePrefixDefs
import IsaWitness.ModelIface.Step.CyclePrefixDefs

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.WkReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! The pre-fetch prefix sets EDSCR.PipeAdv. The write keeps the debug fields used by
readiness and fetch translation, and writing back the MDCCSR overlay leaves it unchanged. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Exception.Drive (Same Keeps)
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.BitFieldSummary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace IsaWitness.Std.UserView.CyclePrefix

#replay_table wk_PipeKeep [
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_BlockBBMSupportLevel,
    #[4, 44, 5, 44, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_BlocknTFaults,
    #[4, 44, 5, 1, 4, 5, 4, 52, 1, 4, 52, 1, 4, 44, 4, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions,
    #[4, 44, 4, 45, 4, 45, 44]),
  (
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom
    , #[4, 4, 45, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 1, 4, 4, 44, 2, 0, 5, 4, 45, 4,
      1, 5, 1, 4, 45, 1, 1, 5, 4, 5, 1, 44, 3, 4, 1, 3, 2, 4, 4, 47, 48, 4, 4, 44, 1, 4, 5, 4,
      45, 2, 4, 5, 44, 1, 5, 5, 1, 4, 44, 1, 1, 1, 5, 2, 0, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_GetS1TTWParams,
    #[4, 4, 47, 44, 2, 38, 38, 44, 38, 1, 38, 44, 38, 44, 38, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_HaveHPDExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_HaveS1TG,
    #[38, 38, 44, 38, 44, 38, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_MaxTxSZ,
    #[4, 44, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_PAMax,
    #[4, 44, 4, 52, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize,
    #[2, 4, 4, 47, 48, 2, 2, 4, 4, 44, 4, 1, 1, 4, 5, 4, 5, 4, 44, 1, 1, 5, 4, 44, 2, 1, 4, 44,
      5, 4, 44, 2, 1, 4, 44, 2, 1, 44, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1DecodeTG0,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1DecodeTG1,
    #[2, 4, 4, 47, 44, 4, 5, 44, 1, 2, 4, 44, 5, 4, 44, 2, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1E0POEnabled,
    #[4, 52, 4, 44, 5, 1, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 44, 5, 4, 45,
      1, 1, 38, 4, 44, 4, 1, 5, 4, 45, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1EPD,
    #[4, 52, 2, 38, 38, 4, 47, 48, 38, 4, 47, 48, 38, 4, 47, 48, 38, 5, 4, 45, 1, 4, 45, 1, 38,
      5, 4, 45, 1, 4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1Enabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 44, 4, 1, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 1, 3, 4, 4, 45, 4, 45, 1, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled,
    #[38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 45, 1, 38, 4, 45, 1, 38, 4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1MinTxSZ,
    #[4, 4, 44, 1, 5, 1, 4, 4, 44, 4, 1, 1, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1TTBR,
    #[2, 38, 38, 4, 45, 1, 38, 4, 47, 48, 38, 4, 44, 1, 38, 5, 4, 44, 1, 4, 45, 1, 38, 5, 4, 44,
      1, 4, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL10,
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
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL2,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2,
      4, 45, 2, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 44, 4,
      5, 4, 45, 4, 45, 2, 1, 1, 2, 4, 5, 44, 1, 4, 5, 4, 45, 4, 45, 2, 2, 1, 2, 1, 4, 4, 44, 5,
      44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4,
      4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1,
      4, 4, 44, 5, 44, 1, 4, 5, 4, 45, 1, 1, 2, 4, 4, 44, 4, 1, 5, 44, 1, 5, 4, 45, 2, 1, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL20,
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
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1TTWParamsEL3,
    #[4, 4, 47, 44, 4, 45, 4, 44, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2, 4, 45, 2,
      4, 45, 2, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 45, 2, 4, 45, 2, 4,
      4, 44, 4, 1, 5, 1, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 44, 1, 4, 5,
      4, 45, 2, 1, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2, 4, 5, 4, 45, 1, 1, 2,
      4, 5, 2, 1, 4, 44, 4, 5, 4, 45, 1, 1, 2, 1, 4, 44, 4, 5, 4, 45, 2, 1, 1, 4, 44, 4, 5, 4,
      45, 1, 1, 2, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4, 4, 44, 1, 4, 5, 4, 45, 2, 1, 2, 1, 4,
      44, 4, 5, 4, 45, 1, 1, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AltPARTIDspace,
    #[38, 38, 4, 52, 1, 38, 4, 52, 4, 44, 5, 4, 44, 2, 1, 1, 38, 4, 52, 44, 38, 4, 52, 5, 1, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AltPIdRealm,
    #[2, 2, 5, 4, 44, 5, 4, 44, 2, 1, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 4, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.AltPIdSecure,
    #[2, 4, 44, 2, 5, 5, 4, 44, 5, 4, 44, 2, 1, 4, 44, 2, 1, 4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 2,
      1, 5, 5, 4, 44, 2, 1, 4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 2, 1, 5, 4, 44, 2, 1, 4, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.BadMode,
    #[4, 4, 47, 48, 2, 4, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 5, 44, 1, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.BranchRecordAllowed,
    #[4, 44, 5, 1, 4, 45, 5, 1, 4, 5, 44, 1, 5, 4, 45, 4, 45, 1, 4, 4, 44, 5, 4, 45, 4, 1, 5, 1,
      4, 44, 4, 1, 5, 4, 45, 1, 1, 1, 5, 1, 2, 5, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 4, 44, 5, 4,
      45, 1, 1, 5, 4, 45, 1, 4, 45, 1, 4, 47, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C27bSelect,
    #[39, 2, 20, 2, 2, 2, 20, 35, 2, 2, 2, 23, 2, 23, 2, 20, 29, 52, 20, 20, 29, 47, 30, 29, 54,
      2, 20, 2, 2, 2, 20, 35, 2, 2, 21, 20, 21, 20, 40, 23, 2, 23, 2, 23, 20, 23, 2, 23, 2, 23,
      20, 29, 44, 23]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C27bSimpleAllowed,
    #[5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 5, 5, 5, 4, 44, 1, 1, 1, 5, 5, 1, 44, 5, 5, 5, 1, 44, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C27cEnsureDebugConfig,
    #[4, 4, 44, 5, 4, 44, 1, 1, 2, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 2,
      0, 4, 4, 45, 4, 1, 5, 4, 45, 1, 1, 4, 52, 4, 45, 4, 52, 4, 45, 2, 0, 4, 4, 45, 4, 1, 5, 4,
      45, 1, 1, 52, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4, 4, 47, 10, 54, 43, 3, 3, 5, 4, 4,
      4, 47, 10, 54, 43, 3, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickBASEOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickBPNOTCTXCMP,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickBPNOTIMPL,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickDATAOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickDEVICETAGSTORE,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickDEVPAGE2,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickINSTRDEVICE,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickLDPOVERLAP,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickLS64UNSUPPORTED,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickMOPSOVERLAP31,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickNVNV1,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickRESBPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickRESTnSZ,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickRESWPMASK,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickS2RESMEMATTR,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickSMD,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickShareability,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickVMSR,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickWBOVERLAPLD,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.C47PickWBOVERLAPST,
    #[4, 4, 47, 10, 54, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ConstrainUnpredictable,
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
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ConstrainUnpredictableBits,
    #[2, 5, 4, 52, 2, 4, 2, 2, 2, 4, 36, 2, 2, 4, 5, 44, 1, 2, 4, 1, 2, 1, 2, 1, 4, 44, 4, 4, 47,
      44, 1, 4, 4, 47, 44, 4, 4, 47, 10, 48, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.CreateAccDescIFetch,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.CurrentSecurityState,
    #[4, 45, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.DBGOSDLR_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.DBGPRCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.DefaultMPAMinfo,
    #[4, 4, 47, 44, 2, 2, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.DoubleLockStatus,
    #[4, 44, 5, 1, 4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 4,
      45, 4, 1, 2, 0, 5, 4, 44, 1, 1, 5, 4, 4, 45, 1, 3, 4, 1, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.EDECCR_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.EL2Enabled,
    #[4, 44, 5, 4, 44, 4, 1, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 4, 44, 1, 3, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ELFromM32,
    #[4, 4, 47, 48, 4, 44, 2, 4, 44, 4, 44, 2, 2, 4, 5, 2, 1, 5, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4,
      45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4,
      44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3,
      2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4,
      44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 5, 4, 4, 44, 2, 0, 5, 4, 45,
      1, 1, 5, 4, 4, 44, 1, 3, 4, 1, 3, 2, 2, 1, 38, 38, 1, 38, 38, 4, 2, 0, 5, 4, 44, 1, 1, 5,
      4, 44, 3, 4, 1, 3, 4, 5, 1, 4, 2, 0, 1, 5, 4, 44, 3, 4, 1, 3, 2, 1, 4, 5, 44, 1, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ELIsInHost,
    #[4, 4, 44, 4, 1, 5, 1, 44, 5, 1, 2, 5, 1, 5, 4, 44, 5, 4, 45, 1, 1, 5, 1, 5, 4, 44, 5, 4,
      45, 4, 45, 1, 1, 4, 44, 4, 47, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 47, 48, 4, 4, 47, 48, 4, 44, 38, 38, 2, 2, 4, 52, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 44, 5, 1, 5, 1, 4, 44, 5, 1, 4, 44, 2, 4, 4, 44, 2, 0, 5, 4, 45, 1, 1, 5, 4, 2, 0, 5, 1,
      4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3, 3, 4, 1, 3, 4, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1,
      1, 5, 4, 4, 4, 44, 5, 4, 45, 4, 45, 1, 1, 1, 3, 4, 1, 3, 5, 4, 5, 1, 4, 44, 5, 4, 45, 1, 1,
      3, 4, 1, 3, 4, 5, 4, 45, 5, 4, 45, 2, 1, 2, 1, 2, 1, 38, 38, 4, 5, 44, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 44, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 44, 5, 1, 4, 44, 5, 1, 4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.EffectiveSCR_EL3_NSE,
    #[4, 44, 5, 1, 4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ExternalInvasiveDebugEnabled,
    #[4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ExternalRootInvasiveDebugEnabled,
    #[4, 44, 5, 1, 4, 44, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 44, 3, 4, 1, 3, 5, 4, 4, 44, 4, 1, 5,
      1, 44, 3, 4, 1, 3]),
  (
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled
    , #[4, 4, 44, 4, 1, 5, 4, 44, 1, 1, 5, 1, 4, 44, 5, 4, 45, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.GenMPAMatEL,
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
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.GenMPAMcurEL,
    #[4, 45, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaltingAllowed,
    #[4, 4, 44, 5, 1, 44, 5, 1, 4, 44, 38, 38, 44, 38, 44, 38, 44, 38, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HasArchVersion,
    #[38, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45, 38, 45,
      38, 45, 38, 45, 38, 45, 38, 45]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Have128BitDescriptorExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Have52BitIPAAndPASpaceExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Have52BitPAExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Have52BitVAExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Have56BitPAExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Have56BitVAExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveAArch32,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 44, 5, 44, 5, 44, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveAArch64,
    #[4, 44, 2, 0, 2, 0, 5, 1, 44, 5, 4, 1, 3, 4, 44, 3, 5, 4, 1, 3, 4, 44, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveAIEExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveAccessFlagUpdateExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveBRBEv1p1,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveBlockBBM,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveDirtyBitModifierExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveDoubleLock,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveE0PDExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveECVExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveEL,
    #[5, 1, 5, 4, 44, 5, 1, 44, 4, 44, 5, 1, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveFeatCMOW,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveFeatHCX,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveFeatMEC,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveFeatSCTLR2,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveFeatTCR2,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveFeatXS,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveMPAMv0p1Ext,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveMPAMv1p1Ext,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveMTE2Ext,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveMTE4Ext,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveMTEAsymFaultExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HavePACExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HavePAN3Ext,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveRME,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveS1PIExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveS1POExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveSME,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveSVE,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveSecureState,
    #[4, 44, 5, 44, 4, 4, 44, 5, 4, 44, 1, 1, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveSmallTranslationTableExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveStatisticalProfiling,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveTHExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveTME,
    #[44]),
  (
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt
    , #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaveVirtHostExt,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Havev8p9Debug,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HighestEL,
    #[4, 44, 5, 1, 4, 44, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ImpDefBits,
    #[5, 4, 52, 4, 44, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4, 45, 1, 5, 4,
      52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 4,
      45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 52, 4, 45, 1, 5, 4, 45, 5, 4, 52, 1, 1, 5, 4, 52, 4, 45,
      1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 4, 52, 1, 5, 1, 5, 1,
      5, 1, 4, 50, 50]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ImpDefBool,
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
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ImpDefInt,
    #[5, 44, 5, 44, 5, 45, 5, 44, 5, 45, 5, 1, 5, 45, 5, 1, 5, 1, 5, 1, 5, 45, 5, 45, 5, 45, 5,
      45, 5, 4, 45, 1, 5, 4, 45, 1, 5, 4, 45, 1, 5, 1, 5, 1, 4, 50, 50]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.IsHCRXEL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.IsSCTLR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 44, 5, 4, 44, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 44, 1, 1, 5, 1, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 44, 5, 44, 1, 5, 4, 44, 5, 4, 4, 44, 4, 1, 5, 4, 45, 1, 1, 2, 1, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.IsTCR2EL1Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 4, 4, 44, 5, 4, 44, 4, 1, 5, 1, 4, 45, 1, 1,
      2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.IsTCR2EL2Enabled,
    #[4, 44, 5, 1, 4, 4, 44, 5, 4, 45, 1, 1, 5, 1, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.MAP_vPARTID,
    #[4, 4, 47, 48, 4, 4, 47, 48, 2, 4, 45, 2, 2, 2, 2, 4, 52, 4, 45, 4, 5, 4, 44, 2, 2, 1, 4,
      45, 5, 4, 45, 2, 2, 1, 2, 2, 1, 38, 38, 4, 45, 2, 2, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.MPAM1_EL1_read,
    #[4, 45, 4, 44, 5, 4, 44, 2, 1, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.MPAM3_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.MPAMisEnabled,
    #[4, 44, 2, 5, 4, 44, 1, 5, 4, 45, 1, 5, 4, 44, 1, 4, 47, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.MPAMisVirtual,
    #[4, 45, 4, 1, 2, 0, 5, 2, 0, 2, 0, 5, 1, 5, 4, 45, 1, 1, 5, 4, 4, 45, 4, 1, 5, 1, 4, 45, 1,
      3, 4, 1, 3, 5, 4, 4, 45, 1, 3, 4, 1, 3, 1, 5, 4, 44, 3, 4, 1, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.NewAccDesc,
    #[4, 4, 47, 44, 2, 4, 45, 2, 4, 45, 4, 44, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
      2, 2, 2, 2, 2, 2, 2, 4, 44, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.PhysicalCountInt,
    #[4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ProfilingBufferEnabled,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 44, 5, 1, 4, 44, 38, 38, 2, 2, 4, 4, 47, 48, 4, 44, 4, 5, 4,
      45, 4, 44, 2, 1, 4, 45, 2, 1, 4, 4, 47, 48, 2, 4, 44, 4, 1, 4, 1, 2, 0, 5, 4, 45, 1, 1, 5,
      4, 4, 45, 1, 3, 4, 1, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.ProfilingBufferOwner,
    #[4, 4, 47, 44, 4, 44, 4, 5, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 4, 45, 2, 4, 5, 1, 4, 44, 4,
      1, 1, 5, 4, 44, 38, 38, 1, 1, 4, 45, 2, 1, 2, 2, 1, 4, 44, 2, 1, 4, 4, 47, 48, 4, 4, 44, 5,
      5, 1, 44, 1, 4, 5, 4, 45, 2, 1, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR,
    #[2, 5, 4, 5, 44, 1, 1, 5, 1, 38, 60, 9, 61, 37, 37, 4, 5, 44, 1, 1, 9, 61, 37, 37, 4, 5, 44,
      1, 1, 9, 61, 37, 37, 4, 5, 44, 1, 1, 0, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 44, 4, 52, 4, 4, 47, 48, 4, 44, 4, 5, 4, 45, 2, 1, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.SDER32_EL3_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.SecurityStateAtEL,
    #[39, 20, 20, 29, 47, 29, 48, 20, 29, 44, 2, 0, 20, 29, 44, 21, 20, 29, 44, 2, 23, 21, 23,
      20, 21, 23, 29, 44, 20, 29, 52, 20, 29, 44, 21, 20, 29, 45, 2, 23, 20, 29, 45, 2, 23, 21,
      20, 21, 40, 20, 29, 45, 20, 29, 44, 2, 38, 60, 22, 61, 37, 37, 20, 29, 44, 21, 40, 29, 44,
      22, 61, 37, 37, 40, 22, 61, 37, 37, 40, 0, 29, 44, 3, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.StatisticalProfilingEnabled,
    #[4, 45, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.StatisticalProfilingEnabled__1,
    #[4, 4, 47, 48, 4, 4, 47, 44, 4, 4, 44, 4, 1, 2, 0, 5, 1, 4, 44, 1, 5, 4, 1, 3, 4, 44, 3, 5,
      1, 4, 4, 44, 5, 4, 45, 1, 1, 4, 44, 38, 38, 2, 2, 4, 5, 1, 4, 44, 1, 5, 1, 4, 4, 47, 48, 2,
      4, 5, 4, 44, 1, 5, 4, 45, 2, 1, 5, 4, 45, 2, 1, 5, 5, 4, 45, 1, 4, 45, 1, 1, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.TTBR0_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.TTBR0_EL2_read,
    #[4, 45, 4, 45, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.TTBR0_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.TTBR1_EL1_read,
    #[4, 45, 4, 44, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.TTBR1_read,
    #[4, 4, 47, 44, 4, 4, 44, 5, 4, 44, 1, 1, 5, 45, 45]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.TranslationRegime,
    #[5, 4, 44, 2, 1, 5, 4, 44, 2, 1, 5, 1, 5, 4, 4, 44, 4, 1, 5, 44, 1, 5, 1, 4, 44, 2, 1, 4,
      44, 4, 47, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Unreachable,
    #[4, 50, 50]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.UsePrimarySpaceEL10,
    #[4, 44, 5, 4, 44, 1, 4, 44, 4, 1, 2, 0, 5, 1, 4, 45, 1, 5, 4, 1, 3, 4, 4, 44, 1, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.UsePrimarySpaceEL2,
    #[4, 44, 5, 4, 44, 1, 4, 44, 4, 1, 5, 1, 4, 45, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.UsingAArch32,
    #[4, 45, 2, 4, 44, 2, 0, 4, 44, 2, 0, 1, 5, 4, 52, 3, 3, 5, 4, 52, 3, 3]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__IMPDEF_bits,
    #[10, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__IMPDEF_integer,
    #[44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__UNKNOWN_PARTIDtype,
    #[4, 47, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__UNKNOWN_PMGtype,
    #[4, 47, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__UNKNOWN_bits,
    #[4, 47, 10, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 47, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.__UNKNOWN_integer,
    #[4, 47, 48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.genMPAM,
    #[4, 4, 47, 44, 4, 4, 47, 48, 4, 4, 47, 48, 4, 2, 0, 2, 0, 5, 4, 45, 1, 1, 5, 4, 4, 45, 1, 3,
      4, 1, 3, 5, 4, 44, 3, 4, 1, 3, 2, 4, 44, 38, 38, 2, 2, 4, 44, 2, 2, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.genPARTID,
    #[4, 44, 4, 45, 2, 5, 1, 4, 44, 5, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.genPMG,
    #[4, 45, 2, 5, 1, 4, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.getMPAM_PARTID,
    #[4, 4, 47, 48, 4, 44, 5, 4, 45, 2, 1, 5, 38, 60, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37,
      5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 4, 45, 2, 1, 0, 44, 38, 60, 9,
      61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61,
      37, 37, 4, 45, 2, 1, 0, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.getMPAM_PMG,
    #[4, 4, 47, 48, 4, 44, 5, 4, 45, 2, 1, 5, 38, 60, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37,
      5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 4, 45, 2, 1, 0, 44, 38, 60, 9,
      61, 37, 37, 4, 44, 2, 1, 9, 61, 37, 37, 5, 4, 45, 1, 1, 9, 61, 37, 37, 4, 44, 2, 1, 9, 61,
      37, 37, 4, 45, 2, 1, 0, 44]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.getNumBreakpoints,
    #[4, 44, 45]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.getNumCtxBreakpoints,
    #[4, 44, 45]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.getNumWatchpoints,
    #[4, 44, 45]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.mapvpmw,
    #[4, 4, 47, 48, 2, 4, 38, 60, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61,
      37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 9, 61, 37, 37, 45, 0,
      2, 1, 51, 2, 2, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_AccessDescriptor,
    #[4, 44, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48,
      4, 44, 4, 44, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_AccessType,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_CacheOp,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_CacheOpScope,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_CacheType,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_Constraint,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_MAIRType,
    #[48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_MPAMinfo,
    #[4, 44, 4, 48, 4, 48, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_MemAtomicOp,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_PARTIDspaceType,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_Regime,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_S1PIRType,
    #[48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_S1TTWParams,
    #[4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 44, 4, 44, 4, 48, 4, 48,
      4, 48, 4, 48, 4, 48, 4, 44, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48, 4, 48,
      4, 44, 1]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_SecurityState,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_TGx,
    #[53]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_TTBR0_Type,
    #[48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_TTBR1_Type,
    #[48]),
  (IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.undefined_VARange,
    #[53])]

private theorem updateSameSlice {w : Nat} (x : BitVec w) (start len : Nat) :
    Sail.BitVec.updateSubrange' x start len (BitVec.slice x start len) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases before : i < start
  · exact getLsbD_update_below _ _ _ _ before
  · by_cases after : start + len ≤ i
    · exact getLsbD_update_above _ _ _ _ after
    · have lower : start ≤ i := by omega
      have inside : i - start < len := by omega
      have back : start + (i - start) = i := by omega
      simp [Sail.BitVec.updateSubrange', BitVec.slice, hi, inside, back]
      cases x[i] <;> simp

private theorem pipeHaltFields (word : BitVec 32) :
    let updated := _update_EDSCR_Type_PipeAdv word 1#1
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE word ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA word ∧
    _get_EDSCR_Type_STATUS updated = _get_EDSCR_Type_STATUS word := by
  simp (config := {decide := true}) [_update_EDSCR_Type_PipeAdv, _get_EDSCR_Type_HDE,
    _get_EDSCR_Type_TDA, _get_EDSCR_Type_STATUS, extract_update_below]

private theorem pipeChannel (r : Regs) :
    BitVec.slice (_update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1) 29 2 =
      BitVec.slice (Register.MDCCSR_EL0.get r) 29 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have few : i = 0 ∨ i = 1 := by omega
  rcases few with rfl | rfl <;>
    simp [BitVec.slice, _update_EDSCR_Type_PipeAdv, Exception.edscrB,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

private theorem pipeWrite_run (s : State) :
    EDSCR_write (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) s =
      .ok () (W pipeRegister () s) := by
  have same := updateSameSlice (Register.MDCCSR_EL0.get s.regs) 29 2
  change Sail.BitVec.updateSubrange (Register.MDCCSR_EL0.get s.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2) =
      Register.MDCCSR_EL0.get s.regs at same
  have setSelf : Register.MDCCSR_EL0.set (Register.MDCCSR_EL0.get s.regs) s.regs = s.regs := by
    simp [Register.MDCCSR_EL0, Regs.ref_BitVec_64, UserView.LocAlg.regmap_set_self]
  unfold EDSCR_write
  simp only [bind, EStateM.bind, PreSail.readReg_apply, PreSail.writeReg_apply, pipeChannel, same,
             setSelf]
  rfl

private theorem pipeViewFields (s : State) :
    let updated := Exception.edscrB (W pipeRegister () s).regs
    _get_EDSCR_Type_HDE updated = _get_EDSCR_Type_HDE (Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_TDA updated = _get_EDSCR_Type_TDA (Exception.edscrB s.regs) ∧
    _get_EDSCR_Type_STATUS updated = _get_EDSCR_Type_STATUS (Exception.edscrB s.regs) := by
  let raw := _update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1
  have overlay := Debug.edscrHaltFields raw (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  have pipe := pipeHaltFields (Exception.edscrB s.regs)
  exact ⟨overlay.1.trans pipe.1, overlay.2.1.trans pipe.2.1, overlay.2.2.trans pipe.2.2⟩

write_keep PipeKeep : pipeRegister

theorem _root_.IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.Halted (u : Unit) :
    PipeKeep (Halted u) :=
  by
  cases u
  refine (PipeKeep.iff _).2 (WKeep.of_eq _ _ fun _ s => ?_)
  rw [Exception.halted_run, Exception.halted_run]
  simp only [Exception.haltedB, pipeViewFields s |>.2.2, mapFin]

#prop_gen ArmFull.Functions.StatisticalProfilingEnabled PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.EDECCR_read PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto by
  wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.TranslationRegime PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.EL2Enabled PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.HaveRME PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.Have52BitPAExt PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_PAMax PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen ArmFull.Functions.CurrentSecurityState PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto

#prop_gen ArmFull.Functions.CreateAccDescIFetch PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
-- Skip EDSCR_read in these dependency lists. Its full return value changes; Halted only reads
-- STATUS.
#prop_gen_slice ArmFull.Functions.DoubleLockStatus PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 5
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.DoubleLockStatus PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 6 44
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.HaltingAllowed PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 56
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.HaltingAllowed PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 57 63
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 45
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 46 53
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptions PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 0 45
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto
#prop_gen_slice ArmFull.Functions.AArch64_GenerateDebugExceptions PipeKeep
    IsaWitness.Std.UserView.CyclePrefix.PipeAuto 46 65
    by wk_replay PipeKeep IsaWitness.Std.UserView.CyclePrefix.PipeAuto

theorem
    _root_.IsaWitness.Std.UserView.CyclePrefix.PipeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint
    (u : Unit) :
    PipeKeep (HaltOnBreakpointOrWatchpoint u) := by
  cases u
  refine (PipeKeep.iff _).2 (WKeep.of_eq _ _ fun _ s => ?_)
  have allowed := (wKeep_iff pipeRegister _).1 ((PipeKeep.iff _).1
    (PipeAuto.ArmFull.Functions.HaltingAllowed ())) () s
  unfold _root_.ArmFull.Functions.HaltOnBreakpointOrWatchpoint
  simp only [bind, EStateM.bind, allowed]
  cases found : HaltingAllowed () s with
  | error e t => rfl
  | ok allowed t =>
    cases allowed <;>
      simp only [EStateM.bind, mapFin, Bool.false_eq_true, ite_false, ite_true,
                 Exception.edscr_read_run,
        (pipeViewFields t).1, pure, EStateM.pure]
    all_goals split <;> rfl

private theorem cfgAt_Pipe (s : State) (va : BitVec 64) :
    cfgAt (W pipeRegister () s) va = cfgAt s va := by
  unfold cfgAt
  simp only
      [FetchCongr.runVal_write ((PipeKeep.iff _).1
                                (PipeAuto.ArmFull.Functions.TranslationRegime _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.EL2Enabled _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.HaveRME _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.Have52BitPAExt _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_PAMax _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    FetchCongr.runVal_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W pipeRegister () s).regs = Register.__tlb_enabled.get s.regs
        from rfl,
    show Register.TCR_EL1.get (W pipeRegister () s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W pipeRegister () s).regs = Register.TCR_EL2.get s.regs from rfl]

private theorem fetchScope_Pipe (s : State) (h : FetchScope s) :
    FetchScope (W pipeRegister () s) := by
  obtain ⟨acc, c, hacc, hs⟩ := h.scope
  refine ⟨⟨h.ready.el0, h.ready.aarch64, h.ready.legal, h.ready.aligned, h.ready.noStep⟩,
    h.softwareStepOff, ⟨acc, c, ?_, ?_⟩⟩
  · simpa only [ifetchAcc, FetchCongr.runVal_write
      ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.CreateAccDescIFetch _))] using hacc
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
    · simpa only [cfgAt_Pipe,
        show (W pipeRegister () s).regs._PC = s.regs._PC from rfl] using hs.cfg
    · simpa only [FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    · simpa only [FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    · simpa only [FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        FetchCongr.runVal_write
        ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)),
        show Register.MDSCR_EL1.get (W pipeRegister () s).regs = Register.MDSCR_EL1.get s.regs
          from rfl] using hs.debugQuiet

private theorem stepReady_Pipe (s : State) (h : StepReady s) :
    StepReady (W pipeRegister () s) := by
  let t := W pipeRegister () s
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  have old := Exception.edscr_read_run s
  obtain ⟨u, result, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [old] at result
  have asWord := (EStateM.Result.ok.inj result).1
  have fields := pipeViewFields s
  refine ⟨⟨h.off.mdscr, ⟨⟨Exception.edscrB t.regs, Debug.edscr_answers t, ?_, ?_, ?_⟩,
      ?_, h.off.noHalt.edecr⟩, ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact fields.1.trans (asWord ▸ hde)
  · exact fields.2.1.trans (asWord ▸ tda)
  · simpa only [show Exception.edscrB t.regs = Exception.edscrB (W pipeRegister () s).regs from rfl,
      fields.2.2, asWord] using status
  · exact CycleAddress.answers_write ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.EDECCR_read _))
      s () h.off.noHalt.edeccr
  · exact CycleAddress.answers_write
      ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s () h.off.speOff
  · exact CycleAddress.answers_write
      ((PipeKeep.iff _).1 (PipeAuto.ArmFull.Functions.BranchRecordAllowed _))
      s () h.off.brbeOff

private theorem userPrefix_state {s t : State} {v : __InstrEnc × BitVec 32}
    (hz : EdesrZero s.regs) (result : userPrefix s = .ok v t) : t = W pipeRegister () s := by
  rw [userPrefix_eq_core s hz, userPrefixCore_before_debug] at result
  simp only [userPrefixA, bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Exception.edscr_read_run,
    pipeWrite_run, PreSail.readReg_apply, EStateM.Result.ok.injEq] at result
  exact result.2.symm

/-- Under the cycle readiness conditions, the complete prefix keeps readiness for fetch. -/
theorem userPrefix_ready {s t : State} {v : __InstrEnc × BitVec 32}
    (ready : StepReady s) (scope : FetchScope s) (result : userPrefix s = .ok v t) :
    StepReady t ∧ FetchScope t :=
  (userPrefix_state ready.cycle.edesrZero result).symm ▸
      ⟨stepReady_Pipe s ready, fetchScope_Pipe s scope⟩


end IsaWitness.Std.UserView.CyclePrefix
end
