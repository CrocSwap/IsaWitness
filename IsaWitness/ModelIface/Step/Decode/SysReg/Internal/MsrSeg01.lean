/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrHelpers

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.KaReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! `KeepsA64EL0` for `AArch64_AutoGen_SysRegWrite__seg0` and `seg1` handlers. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode

#replay_table ka_p0 [
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0,
    #[5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg1,
    #[5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7, 5, 4, 61, 7,
      5, 4, 61, 7, 5, 4, 61, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ACCDATA_EL1_SysRegWrite_8e0ffec0877851f7,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ACTLR_EL1_SysRegWrite_7b28af04d67b98b9,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ACTLR_EL2_SysRegWrite_55fae67ae0a6faf2,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ALLINT_SysRegWrite_28e93c037c43b390,
    #[3, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.APIAKeyLo_EL1_SysRegWrite_19be32b7aee48c9e
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.APIBKeyHi_EL1_SysRegWrite_0d10c61af3148541
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7,
      4, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4,
      4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 5, 61, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 4,
      4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 61, 4, 4, 61, 1, 0, 5, 4, 9, 7, 7, 5, 4, 4, 9, 4, 9,
      7, 2, 4, 7, 2, 5, 4, 61, 61, 4, 61, 61]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_c59654dd3579a2a6
    , #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_9787f6cf7c77decc
    , #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4, 7, 7,
      5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4,
      61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 5, 61, 7, 5, 4,
      4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 61, 4, 4, 61, 1, 0, 5, 4,
      9, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 61, 4, 61, 61]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4, 7, 7,
      5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4,
      61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 5, 61, 7, 5, 4,
      4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 11, 4, 4, 61, 1, 0, 5, 4,
      9, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 11, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTHV_CVAL_EL2_SysRegWrite_a0eabf75b26da37c
    , #[3, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTP_CTL_EL0_SysRegWrite_6000d5c756b25763
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTP_TVAL_EL0_SysRegWrite_4aac8466b90febf7
    , #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 4, 61, 5,
      4, 9, 4, 9, 7, 7, 4, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0,
      7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 5, 61, 7, 5, 4, 4, 9, 7,
      2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 4, 61, 11, 4, 4, 61, 1, 0, 5, 4, 9,
      7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 4, 61, 11, 4, 4, 61, 1, 0, 4, 7, 4, 7, 5,
      4, 9, 4, 9, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 4, 61, 4, 9, 11, 4, 61, 4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CNTVOFF_EL2_SysRegWrite_926108484bd738bb,
    #[3, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CONTEXTIDR_EL1_SysRegWrite_dd8dc6c6937913e2
    , #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CONTEXTIDR_EL2_SysRegWrite_8c6e5eeae39e62ee
    , #[3, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CONTEXTIDR_EL2_SysRegWrite_ba4861401c41da1a
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DAIF_SysRegWrite_523f21b562245414,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61,
      7, 5, 61, 61, 4, 61, 1, 3, 4, 11, 3, 4, 11, 3, 4, 11, 3, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_1e501456d6155d4d,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_6dec972069cd8973,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ded364def59ffa88,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffc42f78aa082453,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 5,
      4, 61, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGCLAIMSET_EL1_SysRegWrite_ebe44f0b96496255
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DSPSR_EL0_SysRegWrite_2829d14e4c67df55,
    #[4, 61, 5, 12, 4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ELR_EL2_SysRegWrite_428ab6f83a3c959c,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ELR_EL2_SysRegWrite_9fa5a0aa6e6a37d8,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ESR_EL1_SysRegWrite_2d18d2815288c81b,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ESR_EL1_SysRegWrite_2e8be6fdfdb29f96,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ESR_EL1_SysRegWrite_c81bcd0055a15f7e,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.FAR_EL3_SysRegWrite_d150ecea5bb2beb8,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.FPCR_SysRegWrite_b4b7f4f4f63e39e4,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 4,
      7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 4, 61, 5, 4, 9, 4, 9,
      7, 7, 4, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7,
      2, 5, 61, 4, 4, 61, 4, 7, 7, 5, 61, 4, 4, 61, 4, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7,
      5, 12, 61, 4, 61, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.FPSR_SysRegWrite_d0a803d1b7d0c76d,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 4,
      7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 4, 61, 5, 4, 9, 4, 9,
      7, 7, 4, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7,
      2, 5, 61, 4, 4, 61, 4, 7, 7, 5, 61, 4, 4, 61, 4, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7,
      5, 12, 61, 4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GPTBR_EL3_SysRegWrite_6f7a8066a1cb6176,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HAFGRTR_EL2_SysRegWrite_9a7efd61edbaec8c,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HCR_EL2_SysRegWrite_f7613e1ff35a2f03,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HDFGRTR_EL2_SysRegWrite_3a295a56b6f65626,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HFGITR_EL2_SysRegWrite_11b3edecdb0dbac6,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HSTR_EL2_SysRegWrite_bdeca187ad74c419,
    #[3, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_7622c42003c1547b
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_BPR0_EL1_SysRegWrite_4ea118667d9d50cd
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181
    , #[3, 1, 4, 61, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_DIR_EL1_SysRegWrite_956e5112d301f88c,
    #[3, 1, 4, 61, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1,
      4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e,
    #[3, 1, 4, 61, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c
    , #[3, 1, 4, 61, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICC_SRE_EL1_SysRegWrite_b4fd95205f21b2e7,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_78fe7c56d4742066
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_20248cc458e10785
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_d831d83b4ca8a5a2
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_1726583f5c5d911a,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_377d2c4427bc7a74,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_3b6fa0a247977dad,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_3b8d5d6ae4931c55,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_3ca439f034b85455,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_60f29686bdc4ef5f,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_7f74a03659a9be73,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_8674efc2931dff61,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_88b3b2552632aea7,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_899098384db50f2b,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_8e2173d5288ec9f6,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_ada04edc200eb7de,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_af9b8f005bb45cf2,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_ce3f5174c2a18c3b,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_d4cc97ca4abc2b38,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICH_LR_EL2_SysRegWrite_fd7b4774b600f5ba,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICV_BPR1_EL1_SysRegWrite_cf350ee97c59e5e0
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ICV_EOIR1_EL1_SysRegWrite_a2fbace49f2a9362
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.MAIR_EL1_SysRegWrite_544016ebf1c83382,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.MAIR_EL1_SysRegWrite_853552cc3b84fd15,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.MDCCINT_EL1_SysRegWrite_fbfdab04982e8c96,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.MECID_RL_A_EL3_SysRegWrite_be910360ddec275a
    , #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.OSDLR_EL1_SysRegWrite_3d852917a7f252a5,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.OSLAR_EL1_SysRegWrite_749a6107662da2a0,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PAN_SysRegWrite_2264c0f921011765,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PIR_EL3_SysRegWrite_159b4ed98919a7a7,
    #[3, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMCCFILTR_EL0_SysRegWrite_458a865c1359047a
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMECR_EL1_SysRegWrite_bfd14cc2e39e3a19,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_09863871a70add8c
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_984883ae00534017
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_9af53f393498a306
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 5, 4, 61, 7, 7, 5, 4, 61, 5, 7, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4,
      61, 1, 0, 4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 4,
      61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61,
      1, 0, 4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 4,
      7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61,
      4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9,
      7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 4, 61,
      7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 61, 11]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMINTENCLR_EL1_SysRegWrite_8264587bba34a8f7
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4,
      61, 4, 7, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1,
      0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2,
      4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSELR_EL0_SysRegWrite_e127f02e29e8e39d,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 4, 7, 1, 0,
      7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4, 61, 1, 0, 5, 7, 4, 61, 4, 7, 5,
      4, 9, 4, 9, 7, 7, 5, 4, 4, 9, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 4, 61, 4, 7, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4,
      9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61,
      4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSSCR_EL1_SysRegWrite_13422cd11e2f6998,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMUACR_EL1_SysRegWrite_5979643cbbbcd74b,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PM_SysRegWrite_b080c52627d6ad22,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.POR_EL2_SysRegWrite_18f30a52eaaac96f,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.POR_EL2_SysRegWrite_d9d23429c1d08a8f,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.POR_EL3_SysRegWrite_09c8bd91786b4cc2,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6,
    #[4, 3, 4, 7, 5, 61, 7, 5, 4, 61, 11, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.RMR_EL2_SysRegWrite_fb0b01388c042301,
    #[4, 9, 1, 4, 3, 4, 7, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 61, 4,
      3, 4, 7, 5, 61, 7, 5, 4, 61, 11, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SCTLR_EL1_SysRegWrite_1f16cf8f72a09413,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SDER32_EL2_SysRegWrite_cf03546943dc260a,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 4, 61, 4, 7, 1, 0, 5, 7, 4, 61, 7, 5, 4, 7, 2, 4, 4,
      61, 7, 2, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMACCESSR_EL1_SysRegWrite_6eda6cd61ef5c926
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMACCESSR_EL1_SysRegWrite_f6ec7d62f3c86b85
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 4, 4,
      61, 1, 0, 1, 0, 1, 0, 5, 4, 61, 7, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 61, 7, 2, 4, 7, 2, 5,
      4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4,
      7, 5, 4, 61, 7, 7, 5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2,
      4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1,
      0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4,
      4, 61, 5, 4, 61, 7, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 4,
      61, 5, 4, 61, 7, 7, 5, 4, 4, 61, 5, 4, 61, 7, 7, 5, 12, 61, 4, 9, 4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 61, 1, 0,
      4, 7, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 12, 5, 4, 4, 61, 7, 5, 61,
      61, 4, 4, 61, 1, 0, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9,
      4, 9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 1, 0, 1, 0, 7, 5, 4, 61, 2, 4, 7, 2, 5, 4, 4, 9, 4,
      9, 7, 2, 4, 7, 2, 5, 61, 4, 4, 61, 7, 5, 61, 4, 4, 61, 7, 5, 4, 4, 61, 7, 5, 12, 61, 4, 9,
      4, 9, 4, 61, 7]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMROOTCR_EL3_SysRegWrite_0baeba57352c9f52
    , #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPMSCR_EL1_SysRegWrite_ad1ae69a7d554d65,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 4, 61, 5, 7, 4, 61, 5, 61, 7, 5, 12, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SPSR_abt_SysRegWrite_fcfb847bea953cff,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.SP_EL2_SysRegWrite_ff905d2134243823,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TCR2_EL2_SysRegWrite_61260f52329ef360,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TCR2_EL2_SysRegWrite_c04bf19f053d56ef,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TCR_EL3_SysRegWrite_7cd20b115677d482,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TPIDR_EL1_SysRegWrite_be51f1ab4eeaabd3,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TPIDR_EL2_SysRegWrite_6e0625002baa042c,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TTBR0_EL3_SysRegWrite_3f52a3edf2b13467,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VBAR_EL2_SysRegWrite_58cf9956b761a13c,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VBAR_EL2_SysRegWrite_89ae3d074e337e2e,
    #[3, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VMECID_A_EL2_SysRegWrite_d4d52ce2ee2e86c2
    , #[3, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VNCR_EL2_SysRegWrite_4acc113d8c83cbf3,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VSTCR_EL2_SysRegWrite_9398e11d9c39d020,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VTCR_EL2_SysRegWrite_087e5f2e2721566e,
    #[3, 1, 4, 9, 1, 5, 12])]
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

open Lean Elab Command in
elab "#ka_msr_msrseg01" : command => do
  let script ← `(Parser.Tactic.tacticSeq| ka_replay_with [] [])
  let names : Array Name := #[
    `ArmFull.Functions.ACCDATA_EL1_SysRegWrite_8e0ffec0877851f7,
    `ArmFull.Functions.ACTLR_EL2_SysRegWrite_55fae67ae0a6faf2,
    `ArmFull.Functions.ALLINT_SysRegWrite_28e93c037c43b390,
    `ArmFull.Functions.APIAKeyLo_EL1_SysRegWrite_19be32b7aee48c9e,
    `ArmFull.Functions.APIBKeyHi_EL1_SysRegWrite_0d10c61af3148541,
    `ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5,
    `ArmFull.Functions.CNTHPS_CTL_EL2_SysRegWrite_c59654dd3579a2a6,
    `ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_9787f6cf7c77decc,
    `ArmFull.Functions.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c,
    `ArmFull.Functions.CNTP_TVAL_EL0_SysRegWrite_4aac8466b90febf7,
    `ArmFull.Functions.CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e,
    `ArmFull.Functions.CONTEXTIDR_EL2_SysRegWrite_8c6e5eeae39e62ee,
    `ArmFull.Functions.CONTEXTIDR_EL2_SysRegWrite_ba4861401c41da1a,
    `ArmFull.Functions.ELR_EL2_SysRegWrite_428ab6f83a3c959c,
    `ArmFull.Functions.ELR_EL2_SysRegWrite_9fa5a0aa6e6a37d8,
    `ArmFull.Functions.ESR_EL1_SysRegWrite_2d18d2815288c81b,
    `ArmFull.Functions.ESR_EL1_SysRegWrite_2e8be6fdfdb29f96,
    `ArmFull.Functions.ESR_EL1_SysRegWrite_c81bcd0055a15f7e,
    `ArmFull.Functions.FAR_EL3_SysRegWrite_d150ecea5bb2beb8,
    `ArmFull.Functions.FPCR_SysRegWrite_b4b7f4f4f63e39e4,
    `ArmFull.Functions.FPSR_SysRegWrite_d0a803d1b7d0c76d,
    `ArmFull.Functions.HAFGRTR_EL2_SysRegWrite_9a7efd61edbaec8c,
    `ArmFull.Functions.HCR_EL2_SysRegWrite_f7613e1ff35a2f03,
    `ArmFull.Functions.HDFGRTR_EL2_SysRegWrite_3a295a56b6f65626,
    `ArmFull.Functions.HFGITR_EL2_SysRegWrite_11b3edecdb0dbac6,
    `ArmFull.Functions.HSTR_EL2_SysRegWrite_bdeca187ad74c419,
    `ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255,
    `ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5,
    `ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_7622c42003c1547b,
    `ArmFull.Functions.ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a,
    `ArmFull.Functions.ICC_BPR0_EL1_SysRegWrite_4ea118667d9d50cd,
    `ArmFull.Functions.ICC_DIR_EL1_SysRegWrite_956e5112d301f88c,
    `ArmFull.Functions.ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3,
    `ArmFull.Functions.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e,
    `ArmFull.Functions.ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c,
    `ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_20248cc458e10785,
    `ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958,
    `ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a,
    `ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_d831d83b4ca8a5a2,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_1726583f5c5d911a,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_377d2c4427bc7a74,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_3b6fa0a247977dad,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_3b8d5d6ae4931c55,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_3ca439f034b85455,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_60f29686bdc4ef5f,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_7f74a03659a9be73,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_8674efc2931dff61,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_88b3b2552632aea7,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_899098384db50f2b,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_8e2173d5288ec9f6,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_ada04edc200eb7de,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_af9b8f005bb45cf2,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_ce3f5174c2a18c3b,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_d4cc97ca4abc2b38,
    `ArmFull.Functions.ICH_LR_EL2_SysRegWrite_fd7b4774b600f5ba,
    `ArmFull.Functions.ICV_BPR1_EL1_SysRegWrite_cf350ee97c59e5e0,
    `ArmFull.Functions.ICV_EOIR1_EL1_SysRegWrite_a2fbace49f2a9362,
    `ArmFull.Functions.MAIR_EL1_SysRegWrite_544016ebf1c83382,
    `ArmFull.Functions.MAIR_EL1_SysRegWrite_853552cc3b84fd15,
    `ArmFull.Functions.MDCCINT_EL1_SysRegWrite_fbfdab04982e8c96,
    `ArmFull.Functions.MECID_RL_A_EL3_SysRegWrite_be910360ddec275a,
    `ArmFull.Functions.OSDLR_EL1_SysRegWrite_3d852917a7f252a5,
    `ArmFull.Functions.OSLAR_EL1_SysRegWrite_749a6107662da2a0,
    `ArmFull.Functions.PAN_SysRegWrite_2264c0f921011765,
    `ArmFull.Functions.PIR_EL3_SysRegWrite_159b4ed98919a7a7,
    `ArmFull.Functions.PMECR_EL1_SysRegWrite_bfd14cc2e39e3a19,
    `ArmFull.Functions.PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d,
    `ArmFull.Functions.PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553,
    `ArmFull.Functions.PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e,
    `ArmFull.Functions.PMSSCR_EL1_SysRegWrite_13422cd11e2f6998,
    `ArmFull.Functions.POR_EL2_SysRegWrite_18f30a52eaaac96f,
    `ArmFull.Functions.POR_EL2_SysRegWrite_d9d23429c1d08a8f,
    `ArmFull.Functions.POR_EL3_SysRegWrite_09c8bd91786b4cc2,
    `ArmFull.Functions.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6,
    `ArmFull.Functions.SCTLR_EL1_SysRegWrite_1f16cf8f72a09413,
    `ArmFull.Functions.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8,
    `ArmFull.Functions.SDER32_EL2_SysRegWrite_cf03546943dc260a,
    `ArmFull.Functions.SPMACCESSR_EL1_SysRegWrite_6eda6cd61ef5c926,
    `ArmFull.Functions.SPMACCESSR_EL1_SysRegWrite_f6ec7d62f3c86b85,
    `ArmFull.Functions.SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e,
    `ArmFull.Functions.SPMROOTCR_EL3_SysRegWrite_0baeba57352c9f52,
    `ArmFull.Functions.SPMSCR_EL1_SysRegWrite_ad1ae69a7d554d65,
    `ArmFull.Functions.SPSR_abt_SysRegWrite_fcfb847bea953cff,
    `ArmFull.Functions.SP_EL2_SysRegWrite_ff905d2134243823,
    `ArmFull.Functions.TCR2_EL2_SysRegWrite_61260f52329ef360,
    `ArmFull.Functions.TCR2_EL2_SysRegWrite_c04bf19f053d56ef,
    `ArmFull.Functions.TCR_EL3_SysRegWrite_7cd20b115677d482,
    `ArmFull.Functions.TPIDR_EL2_SysRegWrite_6e0625002baa042c,
    `ArmFull.Functions.VBAR_EL2_SysRegWrite_58cf9956b761a13c,
    `ArmFull.Functions.VBAR_EL2_SysRegWrite_89ae3d074e337e2e,
    `ArmFull.Functions.VMECID_A_EL2_SysRegWrite_d4d52ce2ee2e86c2,
    `ArmFull.Functions.VSTCR_EL2_SysRegWrite_9398e11d9c39d020,
    `ArmFull.Functions.VTCR_EL2_SysRegWrite_087e5f2e2721566e,
    `ArmFull.Functions.ACTLR_EL1_SysRegWrite_7b28af04d67b98b9,
    `ArmFull.Functions.CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab,
    `ArmFull.Functions.CNTHV_CVAL_EL2_SysRegWrite_a0eabf75b26da37c,
    `ArmFull.Functions.CNTP_CTL_EL0_SysRegWrite_6000d5c756b25763,
    `ArmFull.Functions.CNTVOFF_EL2_SysRegWrite_926108484bd738bb,
    `ArmFull.Functions.CONTEXTIDR_EL1_SysRegWrite_dd8dc6c6937913e2,
    `ArmFull.Functions.DAIF_SysRegWrite_523f21b562245414,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_1e501456d6155d4d,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_6dec972069cd8973,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ded364def59ffa88,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffc42f78aa082453,
    `ArmFull.Functions.DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45,
    `ArmFull.Functions.DBGCLAIMSET_EL1_SysRegWrite_ebe44f0b96496255,
    `ArmFull.Functions.DSPSR_EL0_SysRegWrite_2829d14e4c67df55,
    `ArmFull.Functions.GPTBR_EL3_SysRegWrite_6f7a8066a1cb6176,
    `ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae,
    `ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd,
    `ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b,
    `ArmFull.Functions.ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207,
    `ArmFull.Functions.ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181,
    `ArmFull.Functions.ICC_SRE_EL1_SysRegWrite_b4fd95205f21b2e7,
    `ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a,
    `ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_78fe7c56d4742066,
    `ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0,
    `ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639,
    `ArmFull.Functions.PMCCFILTR_EL0_SysRegWrite_458a865c1359047a,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_09863871a70add8c,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_984883ae00534017,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_9af53f393498a306,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63,
    `ArmFull.Functions.PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c,
    `ArmFull.Functions.PMINTENCLR_EL1_SysRegWrite_8264587bba34a8f7,
    `ArmFull.Functions.PMSELR_EL0_SysRegWrite_e127f02e29e8e39d,
    `ArmFull.Functions.PMUACR_EL1_SysRegWrite_5979643cbbbcd74b,
    `ArmFull.Functions.PM_SysRegWrite_b080c52627d6ad22,
    `ArmFull.Functions.RMR_EL2_SysRegWrite_fb0b01388c042301,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4,
    `ArmFull.Functions.SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798,
    `ArmFull.Functions.SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6,
    `ArmFull.Functions.TPIDR_EL1_SysRegWrite_be51f1ab4eeaabd3,
    `ArmFull.Functions.TTBR0_EL3_SysRegWrite_3f52a3edf2b13467,
    `ArmFull.Functions.VNCR_EL2_SysRegWrite_4acc113d8c83cbf3
  ]
  propGenNames "MsrSeg01" names (mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script

#ka_msr_msrseg01

theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0
        (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 CRn op2 CRm t) :=
      by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0
  ka_replay_with [] []
theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg1
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0
        (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg1 el op0 op1 CRn op2 CRm t) :=
      by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg1
  ka_replay_with [] []

end IsaWitness.Std.UserView.Decode
end
