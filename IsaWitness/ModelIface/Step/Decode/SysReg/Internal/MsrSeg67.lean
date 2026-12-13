/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrHelpers

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.KaReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! `KeepsA64EL0` for `AArch64_AutoGen_SysRegWrite__seg6` and `seg7` handlers. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode

#replay_table ka_p0 [
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6,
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
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg7,
    #[5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61, 5, 61,
      5, 61, 5, 61, 5, 61, 61]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e
    , #[3, 4, 61, 5, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21
    , #[3, 4, 61, 5, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a
    , #[3, 4, 61, 5, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e
    , #[3, 4, 61, 5, 4, 61, 11, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMCR_EL0_SysRegWrite_6a9019dd97aa8af1,
    #[3, 4, 61, 5, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e
    , #[3, 4, 61, 5, 4, 61, 61, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6
    , #[3, 4, 61, 5, 4, 61, 61, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03
    , #[3, 4, 61, 5, 4, 61, 61, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed
    , #[3, 4, 61, 5, 4, 61, 61, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_0923dbc89132e313
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_c10f27e36cfd4438
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_f6918a05ffc46bd6
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73
    , #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 61, 5, 12, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492
    , #[4, 61, 5, 12, 4, 3, 4, 61, 5, 4, 61, 7, 7, 5, 4, 9, 4, 61, 11, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AMUSERENR_EL0_SysRegWrite_048ed8e6dc551988
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBCR_EL1_SysRegWrite_bacf32e45cccac33,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBCR_EL2_SysRegWrite_0f11184bdbd7fffd,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBCR_EL2_SysRegWrite_df7df73141024675,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBFCR_EL1_SysRegWrite_feda6cd6c387772e,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBINFINJ_EL1_SysRegWrite_9211713f1bfc2916
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBSRCINJ_EL1_SysRegWrite_68622081934254f0
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBTGTINJ_EL1_SysRegWrite_3fc8f3855af3c754
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.BRBTS_EL1_SysRegWrite_377bbfb5528b4be3,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERRSELR_EL1_SysRegWrite_91762c9f88299554,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXADDR_EL1_SysRegWrite_279c161c3f15ad75,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXCTLR_EL1_SysRegWrite_906c95adeb6439bf,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXMISC0_EL1_SysRegWrite_58590d278dd5aa2a
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXMISC1_EL1_SysRegWrite_93405d7656da2145
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXMISC2_EL1_SysRegWrite_f9de127bf1e8564c
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXMISC3_EL1_SysRegWrite_cdfbf138332e928b
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXPFGCDN_EL1_SysRegWrite_0c8c2a0a68bbf725
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXPFGCTL_EL1_SysRegWrite_19ab79f4cbeee79c
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.ERXSTATUS_EL1_SysRegWrite_1a78a129cb7959a2
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSCRE0_EL1_SysRegWrite_23a06c4b91079e78,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSCR_EL1_SysRegWrite_59dd068f82662ce4,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSCR_EL1_SysRegWrite_f74f83dd6c534093,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSCR_EL2_SysRegWrite_69ee046b6f0cd4a2,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSCR_EL3_SysRegWrite_7d39fd6ab827245b,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSPR_EL0_SysRegWrite_5641ca6b298c3087,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSPR_EL1_SysRegWrite_12e427956c7e46df,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSPR_EL1_SysRegWrite_f94f037e4dc25b54,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSPR_EL2_SysRegWrite_f0fb2104021e0393,
    #[3, 1, 4, 9, 1, 4, 61, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.GCSPR_EL3_SysRegWrite_2c3789955c87eb01,
    #[3, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PAR_EL1_SysRegWrite_0aa8c34fdfcc39e2,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMBLIMITR_EL1_SysRegWrite_9f8902df06f4b415
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMBPTR_EL1_SysRegWrite_2410b0966d5ddbf7,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMBSR_EL1_SysRegWrite_0ff3921bb4e54efe,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSCR_EL1_SysRegWrite_fdb38cc2774305af,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSCR_EL2_SysRegWrite_7385521905c06717,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSCR_EL2_SysRegWrite_f1e32220b80ae0a4,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSDSFR_EL1_SysRegWrite_901911a3c277ed48,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSEVFR_EL1_SysRegWrite_6c21e3dccd48ac4c,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSFCR_EL1_SysRegWrite_a5237420ae2ed681,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSICR_EL1_SysRegWrite_de6d86a26e6231b5,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSIRR_EL1_SysRegWrite_abca87d9ccb14a13,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSLATFR_EL1_SysRegWrite_6af1adf09fbb97a5
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMSNEVFR_EL1_SysRegWrite_0f72514b1c6d06c6
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.RCWMASK_EL1_SysRegWrite_41a34d24e689c9c2,
    #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.RCWSMASK_EL1_SysRegWrite_ac52083fadb4f430
    , #[3, 1, 4, 61, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (
    IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52
    , #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 4, 4, 4, 61, 5, 4, 9, 4, 9, 7, 7, 4, 7, 7,
      5, 4, 4, 61, 7, 5, 61, 61, 4, 4, 61, 1, 0, 7, 5, 4, 4, 9, 4, 9, 7, 2, 4, 7, 2, 5, 61, 61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TTBR0_EL1_SysRegWrite_1418275ded3dcceb,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TTBR0_EL2_SysRegWrite_4eaec85b078ecd3b,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TTBR0_EL2_SysRegWrite_6f2504a3aff125cc,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TTBR1_EL1_SysRegWrite_4d156e352c93f29e,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TTBR1_EL1_SysRegWrite_949dc27ace2a7dbe,
    #[3, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.TTBR1_EL2_SysRegWrite_2b203badd6cd49c7,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VDISR_EL2_SysRegWrite_22757a602e967277,
    #[3, 1, 4, 9, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VDISR_EL2_SysRegWrite_d4de228de4dce7ee,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VSESR_EL2_SysRegWrite_9e724bce6c5a8288,
    #[3, 1, 4, 9, 1, 5, 12]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.VTTBR_EL2_SysRegWrite_e5049cda9fc04134,
    #[3, 1, 4, 9, 1, 5, 12])]
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

open Lean Elab Command in
elab "#ka_msr_msrseg67" : command => do
  let script ← `(Parser.Tactic.tacticSeq| ka_replay_with [] [])
  let names : Array Name := #[
    `ArmFull.Functions.AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e,
    `ArmFull.Functions.AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21,
    `ArmFull.Functions.AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a,
    `ArmFull.Functions.AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e,
    `ArmFull.Functions.AMCR_EL0_SysRegWrite_6a9019dd97aa8af1,
    `ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e,
    `ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6,
    `ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03,
    `ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_0923dbc89132e313,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_c10f27e36cfd4438,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b,
    `ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_f6918a05ffc46bd6,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64,
    `ArmFull.Functions.AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe,
    `ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492,
    `ArmFull.Functions.AMUSERENR_EL0_SysRegWrite_048ed8e6dc551988,
    `ArmFull.Functions.BRBCR_EL1_SysRegWrite_bacf32e45cccac33,
    `ArmFull.Functions.BRBCR_EL2_SysRegWrite_0f11184bdbd7fffd,
    `ArmFull.Functions.BRBCR_EL2_SysRegWrite_df7df73141024675,
    `ArmFull.Functions.BRBFCR_EL1_SysRegWrite_feda6cd6c387772e,
    `ArmFull.Functions.BRBINFINJ_EL1_SysRegWrite_9211713f1bfc2916,
    `ArmFull.Functions.BRBSRCINJ_EL1_SysRegWrite_68622081934254f0,
    `ArmFull.Functions.BRBTGTINJ_EL1_SysRegWrite_3fc8f3855af3c754,
    `ArmFull.Functions.BRBTS_EL1_SysRegWrite_377bbfb5528b4be3,
    `ArmFull.Functions.ERRSELR_EL1_SysRegWrite_91762c9f88299554,
    `ArmFull.Functions.ERXADDR_EL1_SysRegWrite_279c161c3f15ad75,
    `ArmFull.Functions.ERXCTLR_EL1_SysRegWrite_906c95adeb6439bf,
    `ArmFull.Functions.ERXMISC0_EL1_SysRegWrite_58590d278dd5aa2a,
    `ArmFull.Functions.ERXMISC1_EL1_SysRegWrite_93405d7656da2145,
    `ArmFull.Functions.ERXMISC2_EL1_SysRegWrite_f9de127bf1e8564c,
    `ArmFull.Functions.ERXMISC3_EL1_SysRegWrite_cdfbf138332e928b,
    `ArmFull.Functions.ERXPFGCDN_EL1_SysRegWrite_0c8c2a0a68bbf725,
    `ArmFull.Functions.ERXPFGCTL_EL1_SysRegWrite_19ab79f4cbeee79c,
    `ArmFull.Functions.ERXSTATUS_EL1_SysRegWrite_1a78a129cb7959a2,
    `ArmFull.Functions.GCSCR_EL1_SysRegWrite_59dd068f82662ce4,
    `ArmFull.Functions.GCSCR_EL3_SysRegWrite_7d39fd6ab827245b,
    `ArmFull.Functions.GCSPR_EL1_SysRegWrite_12e427956c7e46df,
    `ArmFull.Functions.GCSPR_EL1_SysRegWrite_f94f037e4dc25b54,
    `ArmFull.Functions.GCSPR_EL3_SysRegWrite_2c3789955c87eb01,
    `ArmFull.Functions.PMBLIMITR_EL1_SysRegWrite_9f8902df06f4b415,
    `ArmFull.Functions.PMBPTR_EL1_SysRegWrite_2410b0966d5ddbf7,
    `ArmFull.Functions.PMBSR_EL1_SysRegWrite_0ff3921bb4e54efe,
    `ArmFull.Functions.PMSCR_EL1_SysRegWrite_fdb38cc2774305af,
    `ArmFull.Functions.PMSCR_EL2_SysRegWrite_7385521905c06717,
    `ArmFull.Functions.PMSCR_EL2_SysRegWrite_f1e32220b80ae0a4,
    `ArmFull.Functions.PMSDSFR_EL1_SysRegWrite_901911a3c277ed48,
    `ArmFull.Functions.PMSEVFR_EL1_SysRegWrite_6c21e3dccd48ac4c,
    `ArmFull.Functions.PMSFCR_EL1_SysRegWrite_a5237420ae2ed681,
    `ArmFull.Functions.PMSICR_EL1_SysRegWrite_de6d86a26e6231b5,
    `ArmFull.Functions.PMSIRR_EL1_SysRegWrite_abca87d9ccb14a13,
    `ArmFull.Functions.PMSLATFR_EL1_SysRegWrite_6af1adf09fbb97a5,
    `ArmFull.Functions.PMSNEVFR_EL1_SysRegWrite_0f72514b1c6d06c6,
    `ArmFull.Functions.VDISR_EL2_SysRegWrite_22757a602e967277,
    `ArmFull.Functions.VDISR_EL2_SysRegWrite_d4de228de4dce7ee,
    `ArmFull.Functions.VSESR_EL2_SysRegWrite_9e724bce6c5a8288,
    `ArmFull.Functions.GCSCRE0_EL1_SysRegWrite_23a06c4b91079e78,
    `ArmFull.Functions.GCSCR_EL1_SysRegWrite_f74f83dd6c534093,
    `ArmFull.Functions.GCSCR_EL2_SysRegWrite_69ee046b6f0cd4a2,
    `ArmFull.Functions.GCSPR_EL0_SysRegWrite_5641ca6b298c3087,
    `ArmFull.Functions.GCSPR_EL2_SysRegWrite_f0fb2104021e0393,
    `ArmFull.Functions.PAR_EL1_SysRegWrite_0aa8c34fdfcc39e2,
    `ArmFull.Functions.RCWMASK_EL1_SysRegWrite_41a34d24e689c9c2,
    `ArmFull.Functions.RCWSMASK_EL1_SysRegWrite_ac52083fadb4f430,
    `ArmFull.Functions.S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52,
    `ArmFull.Functions.TTBR0_EL1_SysRegWrite_1418275ded3dcceb,
    `ArmFull.Functions.TTBR0_EL2_SysRegWrite_4eaec85b078ecd3b,
    `ArmFull.Functions.TTBR0_EL2_SysRegWrite_6f2504a3aff125cc,
    `ArmFull.Functions.TTBR1_EL1_SysRegWrite_4d156e352c93f29e,
    `ArmFull.Functions.TTBR1_EL1_SysRegWrite_949dc27ace2a7dbe,
    `ArmFull.Functions.TTBR1_EL2_SysRegWrite_2b203badd6cd49c7,
    `ArmFull.Functions.VTTBR_EL2_SysRegWrite_e5049cda9fc04134
  ]
  propGenNames "MsrSeg67" names (mkIdent `IsaWitness.Std.UserView.Decode.KeepsA64EL0)
    (mkIdent `IsaWitness.Std.UserView.Decode.KAAuto) script

#ka_msr_msrseg67

theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0
        (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6 el op0 op1 CRn op2 CRm t) :=
      by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg6
  ka_replay_with [] []
theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg7
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0
        (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg7 el op0 op1 CRn op2 CRm t) :=
      by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg7
  ka_replay_with [] []

end IsaWitness.Std.UserView.Decode
end
