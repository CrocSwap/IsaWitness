/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.KaReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! Shared EL0-reachable helper lemmas for `AArch64_AutoGen_SysRegWrite` and `AArch64_SysRegWrite`.
    -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode

#replay_table ka_p0 [
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch32_CurrentCond,
    #[9]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_GetNumEventCountersAccessible,
    #[4, 4, 15, 21, 4, 61, 4, 3, 4, 7, 1, 0, 5, 61, 7, 5, 4, 7, 2, 4, 3, 7, 2, 4, 5, 4, 9, 1, 4,
      5, 7, 4, 61, 4, 7, 7, 5, 4, 61, 60, 60, 7, 7, 7, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_ImpDefSysRegWrite,
    #[12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_SystemAccessTrap,
    #[4, 4, 61, 4, 7, 5, 3, 7, 7, 4, 28, 4, 61, 1, 4, 61, 4, 61, 13]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_UnallocatedSysRegAccess,
    #[43, 45, 45, 54, 15, 54, 20, 1, 45, 45, 54, 9, 45, 48, 45, 48, 1, 0, 46, 45, 54, 9, 48, 48,
      46, 45, 54, 61, 2, 45, 48, 2, 45, 46, 45, 54, 61, 46, 48, 54, 61, 48, 45, 45, 54, 9, 45,
      48, 1, 0, 48, 46, 45, 48, 2, 45, 45, 54, 9, 45, 48, 46, 48, 45, 54, 9, 48, 2, 1, 0, 1, 1,
      45, 54, 61, 1, 1, 1, 0, 45, 45, 54, 61, 1, 0, 48, 46, 45, 45, 54, 9, 48, 2, 45, 48, 2, 1,
      0, 45, 45, 54, 9, 45, 48, 1, 0, 1, 0, 1, 0, 45, 48, 48, 46, 45, 45, 54, 9, 48, 2, 45, 48,
      2, 46, 45, 54, 61, 2, 45, 48, 2, 46, 45, 48, 2, 45, 45, 54, 9, 48, 2, 1, 0, 1, 0, 1, 50,
      46, 45, 50, 2, 2, 46, 45, 45, 54, 61, 45, 45, 54, 9, 45, 48, 48, 46, 54, 61, 48, 2, 2, 46,
      45, 45, 45, 54, 61, 45, 48, 46, 45, 54, 9, 48, 48, 1, 0, 45, 45, 54, 61, 46, 45, 54, 9, 48,
      48, 46, 54, 61, 48, 46, 45, 45, 45, 54, 61, 46, 45, 54, 9, 48, 48, 46, 54, 61, 54, 61, 2,
      2, 2, 2, 46, 45, 45, 54, 9, 46, 45, 45, 54, 61, 1, 0, 46, 45, 54, 9, 48, 48, 46, 45, 45,
      54, 61, 48, 2, 45, 48, 2, 46, 54, 61, 54, 61, 45, 54, 9, 46, 45, 45, 54, 61, 1, 0, 46, 45,
      54, 9, 48, 48, 46, 45, 45, 54, 61, 48, 2, 45, 48, 2, 46, 54, 61, 54, 61, 45, 54, 9, 46, 54,
      61, 45, 54, 9, 46, 54, 61, 48, 2, 2, 46, 45, 46, 46, 46, 54, 61, 45, 54, 61, 49, 46, 46,
      54, 61, 45, 54, 61, 49, 46, 46, 54, 61, 45, 54, 61, 49, 46, 46, 54, 61, 45, 54, 61, 49, 46,
      46, 54, 61, 45, 54, 61, 49, 46, 46, 54, 61, 45, 54, 61, 49, 48, 48, 2, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTR0_EL0_set,
    #[1, 4, 9, 4, 9, 4, 11, 4, 9, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.C27cEnsureDebugConfig,
    #[4, 4, 61, 5, 4, 61, 7, 7, 1, 4, 9, 1, 0, 4, 4, 9, 4, 7, 5, 4, 9, 7, 7, 4, 28, 4, 9, 1, 0,
      4, 4, 9, 4, 7, 5, 4, 9, 7, 7, 4, 28, 4, 9, 4, 28, 4, 9, 1, 0, 4, 4, 9, 4, 7, 5, 4, 9, 7, 7,
      28, 5, 4, 4, 4, 15, 37, 34, 11, 2, 2, 5, 4, 4, 4, 15, 37, 34, 11, 2, 2, 5, 4, 4, 4, 15, 37,
      34, 11, 2, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ConditionSyndrome,
    #[4, 4, 15, 19, 4, 4, 15, 19, 4, 61, 5, 4, 61, 3, 5, 1, 4, 4, 61, 5, 61, 7, 1, 7, 4, 61, 5,
      1, 1, 7, 1, 4, 61, 1, 7, 1, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ConstrainUnpredictableBool,
    #[4, 15, 20]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ConstrainUnpredictableInteger,
    #[4, 28, 4, 4, 15, 61, 4, 5, 4, 4, 15, 20, 1, 7, 5, 4, 4, 15, 37, 34, 1, 7, 7, 4, 4, 15, 34,
      7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CurrentSecurityState,
    #[3, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGDTR_EL0_write,
    #[1, 4, 61, 1, 0, 4, 61, 1, 0, 11, 5, 4, 4, 9, 11, 2, 4, 4, 61, 5, 4, 9, 11, 4, 9, 11, 2, 5,
      4, 4, 9, 11, 2, 4, 4, 61, 5, 4, 9, 11, 4, 9, 11, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.EDSCR_read,
    #[4, 9, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.EL2Enabled,
    #[4, 61, 5, 4, 61, 4, 7, 1, 0, 5, 7, 61, 5, 4, 7, 2, 4, 4, 61, 7, 2, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ELIsInHost,
    #[4, 4, 61, 4, 7, 5, 7, 61, 5, 7, 1, 5, 7, 5, 4, 61, 5, 4, 9, 7, 7, 5, 7, 5, 4, 61, 5, 4, 9,
      4, 9, 7, 7, 4, 61, 4, 15, 20]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ELStateUsingAArch32,
    #[4, 4, 15, 20, 4, 4, 15, 20, 4, 61, 60, 60, 1, 1, 4, 28, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ELStateUsingAArch32K,
    #[4, 61, 5, 7, 5, 7, 4, 61, 5, 7, 4, 61, 1, 4, 4, 61, 1, 0, 5, 4, 9, 7, 7, 5, 4, 1, 0, 5, 7,
      4, 9, 7, 5, 4, 7, 2, 4, 4, 61, 7, 2, 2, 4, 7, 2, 4, 5, 7, 4, 61, 1, 0, 1, 0, 5, 4, 9, 7, 7,
      5, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 7, 2, 4, 7, 2, 5, 4, 5, 7, 4, 61, 5, 4, 9, 7, 7, 2, 4,
      7, 2, 4, 5, 3, 5, 3, 1, 7, 1, 7, 60, 60, 4, 5, 61, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ELUsingAArch32,
    #[4, 61, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.EffectiveMDSELR_EL1_BANK,
    #[4, 61, 4, 61, 5, 7, 4, 4, 61, 1, 0, 1, 0, 5, 7, 3, 4, 7, 5, 4, 9, 7, 7, 5, 4, 7, 2, 4, 3,
      4, 7, 1, 0, 5, 4, 9, 7, 7, 5, 4, 61, 2, 4, 7, 2, 2, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 7, 4, 9,
      1, 5, 1, 1, 4, 4, 15, 37, 34, 1, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.EffectiveSCR_EL3_NS,
    #[4, 61, 5, 7, 4, 61, 5, 7, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ExceptionSyndrome,
    #[4, 4, 15, 61, 1, 1, 1, 1, 1, 1, 1, 1, 4, 61, 1, 4, 61, 1, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GetNumEventCounters,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.Halted,
    #[4, 4, 61, 4, 7, 5, 7, 4, 61, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HasArchVersion,
    #[60, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60, 9, 60,
      9, 60, 9, 60, 9]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveAArch32,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveAArch32EL,
    #[5, 61, 5, 61, 5, 61, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveAArch64,
    #[4, 61, 1, 0, 1, 0, 5, 7, 61, 5, 4, 7, 2, 4, 61, 2, 5, 4, 7, 2, 4, 61, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveEL,
    #[5, 7, 5, 4, 61, 5, 7, 61, 4, 61, 5, 7, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveFGTExt,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveFeatHPMN0,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveFeatTIDCP1,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveIDSExt,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveRME,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveSecureEL2Ext,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveSecureState,
    #[4, 61, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveStatisticalProfilingv1p2,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveVirtHostExt,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.Havev8p9Debug,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HighestEL,
    #[4, 61, 5, 7, 4, 61, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_SRE_EL1_read,
    #[4, 4, 15, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 9, 9]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ImpDefBool,
    #[5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 7, 5, 7, 5, 9, 5, 7, 5, 9, 5, 4, 61, 4,
      7, 5, 7, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5,
      9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 3, 7, 5, 4, 9, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 9,
      5, 9, 5, 4, 9, 5, 9, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9,
      5, 9, 5, 9, 5, 9, 5, 9, 5, 7, 5, 7, 5, 9, 5, 9, 5, 7, 5, 9, 5, 9, 5, 4, 9, 4, 7, 5, 4, 9,
      7, 7, 5, 4, 9, 4, 7, 5, 4, 9, 7, 7, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 7, 5, 7, 5, 7,
      5, 4, 9, 7, 5, 4, 9, 7, 5, 9, 5, 9, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 9, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 9,
      5, 9, 5, 9, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 9, 5, 9, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9,
      5, 9, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 9, 5, 7, 5, 9, 5, 9, 5, 9, 5, 7, 5, 9,
      5, 9, 5, 9, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 61, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 9, 5, 7, 5, 7, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 4,
      61, 7, 5, 7, 5, 7, 5, 7, 5, 9, 5, 9, 5, 4, 4, 9, 5, 7, 9, 7, 5, 9, 5, 9, 5, 9, 5, 9, 5, 9,
      5, 9, 5, 9, 5, 7, 5, 9, 5, 7, 5, 7, 5, 9, 5, 9, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7, 5, 7,
      5, 7, 5, 7, 4, 28, 30]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ImpDefInt,
    #[5, 61, 5, 61, 5, 9, 5, 61, 5, 9, 5, 7, 5, 9, 5, 7, 5, 7, 5, 7, 5, 9, 5, 9, 5, 9, 5, 9, 5,
      4, 9, 7, 5, 4, 9, 7, 5, 4, 9, 7, 5, 7, 5, 7, 4, 28, 30]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsCurrentSecurityState,
    #[4, 61, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsFeatureImplemented,
    #[4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsG1ActivityMonitorImplemented,
    #[4, 28, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented,
    #[4, 28, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsHighestEL,
    #[4, 61, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsInHost,
    #[3, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsSecureBelowEL3,
    #[4, 61, 5, 4, 61, 7, 4, 4, 61, 5, 4, 61, 4, 7, 5, 7, 4, 61, 7, 7, 5, 7, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.IsSecureEL2Enabled,
    #[4, 4, 61, 5, 61, 7, 5, 4, 61, 5, 4, 4, 61, 4, 7, 5, 4, 9, 7, 7, 1, 7, 61, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.MPAM3_EL3_read,
    #[4, 9, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.NumBreakpointsImplemented,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.NumWatchpointsImplemented,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PhysicalCountInt,
    #[4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ResetSMEState,
    #[1, 1, 1, 4, 1, 4, 40, 4, 9, 4, 11, 1, 7, 1, 7, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ResetSVEState,
    #[1, 1, 4, 1, 4, 40, 4, 9, 4, 11, 1, 7, 1, 7, 1, 1, 4, 1, 4, 40, 4, 9, 4, 11, 1, 7, 1, 7, 4,
      11, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SCR_GEN_read,
    #[4, 61, 4, 28, 4, 4, 15, 19, 4, 61, 4, 5, 4, 9, 1, 7, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SCTLR_read,
    #[4, 4, 15, 19, 1, 4, 5, 9, 5, 9, 5, 9, 4, 61, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SecureOnlyImplementation,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SetPSTATE_SM,
    #[3, 5, 4, 61, 3, 11, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SetPSTATE_SVCR,
    #[4, 61, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SetPSTATE_ZA,
    #[3, 5, 4, 61, 3, 11, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ThisInstr,
    #[9]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ThisInstrAddr,
    #[4, 5, 7, 5, 61, 7, 4, 28, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.Unreachable,
    #[4, 28, 30]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.UsingAArch32,
    #[3, 1, 4, 61, 1, 0, 4, 61, 1, 0, 7, 5, 4, 28, 2, 2, 5, 4, 28, 2, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.X_read,
    #[4, 28, 4, 28, 5, 4, 61, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.X_set,
    #[4, 28, 4, 28, 5, 61, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__IMPDEF_boolean,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__IMPDEF_integer,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__UNKNOWN_PASpace,
    #[4, 15, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__UNKNOWN_bits,
    #[4, 15, 37, 19]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__UNKNOWN_boolean,
    #[4, 15, 20]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field,
    #[4, 9, 1, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field,
    #[4, 9, 1, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field,
    #[4, 9, 1, 4, 9, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_CNTHPS_CTL_EL2,
    #[1, 4, 9, 4, 11, 4, 9, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_CNTHP_CTL_EL2,
    #[1, 4, 9, 4, 11, 4, 9, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_CNTHVS_CTL_EL2,
    #[1, 4, 9, 4, 11, 4, 9, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_CNTHV_CTL_EL2,
    #[1, 4, 9, 4, 11, 4, 9, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_CNTP_CTL_EL0,
    #[1, 4, 9, 4, 11, 4, 9, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_CNTV_CTL_EL0,
    #[1, 4, 9, 4, 11, 4, 9, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_FPCR,
    #[1, 4, 9, 4, 11, 4, 9, 4, 11, 4, 9, 4, 11, 4, 9, 4, 11, 4, 61, 1, 0, 4, 61, 1, 0, 4, 61, 1,
      0, 4, 61, 1, 0, 4, 61, 1, 0, 4, 61, 1, 0, 4, 61, 1, 0, 4, 61, 5, 4, 9, 11, 7, 5, 4, 4, 9,
      11, 2, 2, 5, 4, 4, 9, 11, 2, 2, 5, 4, 4, 9, 11, 2, 2, 5, 4, 4, 9, 11, 2, 2, 5, 4, 4, 9, 11,
      2, 2, 5, 4, 4, 9, 11, 2, 2, 5, 4, 4, 9, 11, 2, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.__set_PMCR_EL0,
    #[1, 4, 9, 4, 11, 4, 9, 4, 11, 4, 9, 4, 11, 4, 61, 1, 0, 4, 9, 1, 0, 4, 9, 4, 11, 4, 9, 11,
      5, 4, 4, 9, 11, 2, 2, 5, 4, 4, 9, 11, 2, 2]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.getNumBreakpoints,
    #[4, 61, 9]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.getNumCtxBreakpoints,
    #[4, 61, 9]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.getNumWatchpoints,
    #[4, 61, 9]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.get_R,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.set_R,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.undefined_Constraint,
    #[33]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.undefined_Exception,
    #[33]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.undefined_ExceptionRecord,
    #[4, 61, 4, 19, 4, 19, 4, 61, 4, 19, 4, 20, 4, 20, 4, 19, 4, 19, 4, 20, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.undefined_FullAddress,
    #[4, 61, 4, 19, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.undefined_ICC_SRE_EL1_Type,
    #[19]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.undefined_PASpace,
    #[33])]
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

#prop_gen ArmFull.Functions.EDSCR_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.EL2Enabled IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.ELIsInHost IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.IsInHost IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.SCTLR_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.HaveEL IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.IsFeatureImplemented IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.EffectiveHCR_EL2_NVx IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.EffectiveHCR_EL2_E2H IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.EffectiveTGE IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.IsSecureEL2Enabled IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.ExceptionSyndrome IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.ThisInstrAddr IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.ThisInstr IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.IsHighestEL IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.Halted IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.HaveSecureState IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.EffectiveSCR_EL3_NS IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.HaveRME IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.HaveSecureEL2Ext IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.Unreachable IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]

namespace KAAuto.ArmFull.Functions
theorem SecurityStateAtEL : ∀ el, KeepsA64EL0 (_root_.ArmFull.Functions.SecurityStateAtEL el) := by
  intro el; unfold _root_.ArmFull.Functions.SecurityStateAtEL
  ka_steps_no_unfold
  all_goals (split <;> ka_steps_no_unfold)
end KAAuto.ArmFull.Functions

#prop_gen ArmFull.Functions.IsCurrentSecurityState IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.EffectiveMDSELR_EL1_BANK IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.ICC_SRE_EL1_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.MPAM3_EL3_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.PhysicalCountInt IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGDTR_EL0_write IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.AMEVCNTR0_EL0_set IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.IsG1ActivityMonitorImplemented
    IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented
    IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.AArch64_GetNumEventCountersAccessible
    IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field
    IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field
    IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field
    IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_CNTHPS_CTL_EL2 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_CNTHP_CTL_EL2 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_CNTHVS_CTL_EL2 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_CNTHV_CTL_EL2 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_CNTP_CTL_EL0 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_CNTV_CTL_EL0 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_FPCR IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.__set_PMCR_EL0 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.SetPSTATE_SVCR IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.HaveFGTExt IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.HaveIDSExt IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.HaveFeatTIDCP1 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.AArch32_CurrentCond IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.ConstrainUnpredictableBool IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]

namespace KAAuto.ArmFull.Functions
theorem read_gpr : ∀ n, KeepsA64EL0 (_root_.ArmFull.Functions.read_gpr n) := by
  intro n; unfold _root_.ArmFull.Functions.read_gpr
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => exact ka_read _
  | _ + 30 => exact ka_read _

theorem write_gpr : ∀ n v, KeepsA64EL0 (_root_.ArmFull.Functions.write_gpr n v) := by
  intro n v; unfold _root_.ArmFull.Functions.write_gpr
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
      exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | _ + 30 => exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem get_R : ∀ n, KeepsA64EL0 (_root_.ArmFull.Functions.get_R n) := by
  intro n; unfold _root_.ArmFull.Functions.get_R; ka_replay_with [] []

theorem set_R : ∀ n v, KeepsA64EL0 (_root_.ArmFull.Functions.set_R n v) := by
  intro n v; unfold _root_.ArmFull.Functions.set_R; ka_replay_with [] []

theorem X_read : ∀ n w, KeepsA64EL0 (_root_.ArmFull.Functions.X_read n w) := by
  intro n w; unfold _root_.ArmFull.Functions.X_read; ka_replay_with [] []

theorem X_set : ∀ n w v, KeepsA64EL0 (_root_.ArmFull.Functions.X_set n w v) := by
  intro n w v; unfold _root_.ArmFull.Functions.X_set; ka_replay_with [] []

theorem ConditionHolds : ∀ cond, KeepsA64EL0 (_root_.ArmFull.Functions.ConditionHolds cond) := by
  intro cond; unfold _root_.ArmFull.Functions.ConditionHolds
  ka_steps_no_unfold
  all_goals (split <;> ka_steps_no_unfold)

theorem ConditionSyndrome : ∀ u, KeepsA64EL0 (_root_.ArmFull.Functions.ConditionSyndrome u) := by
  intro u; unfold _root_.ArmFull.Functions.ConditionSyndrome; ka_replay_with [] []

theorem AArch64_SystemAccessTrapSyndrome : ∀ instr ec,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_SystemAccessTrapSyndrome instr ec) := by
  intro instr ec; unfold _root_.ArmFull.Functions.AArch64_SystemAccessTrapSyndrome
  ka_steps_no_unfold
  all_goals (split <;> ka_steps_no_unfold)

theorem AArch64_SystemAccessTrap : ∀ el ec,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_SystemAccessTrap el ec) := by
  intro el ec; unfold _root_.ArmFull.Functions.AArch64_SystemAccessTrap; ka_replay_with [] []

theorem AArch64_ImpDefSysRegWrite : ∀ op0 op1 crn crm op2 t,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_ImpDefSysRegWrite op0 op1 crn crm op2 t) := by
  intro op0 op1 crn crm op2 t; unfold _root_.ArmFull.Functions.AArch64_ImpDefSysRegWrite
  ka_replay_with
                                                                                              []
                                                                                              []

theorem AArch64_UnallocatedSysRegAccess : ∀ op0 op1 crn op2 crm r t,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm r t)
        :=
      by
  intro op0 op1 crn op2 crm r t
  unfold _root_.ArmFull.Functions.AArch64_UnallocatedSysRegAccess
  ka_replay_with [] []
end KAAuto.ArmFull.Functions

end IsaWitness.Std.UserView.Decode
end
