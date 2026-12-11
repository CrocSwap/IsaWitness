/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead00
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead01
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead02
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead03
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead04
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead05

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem kse_ID_MMFR2_EL1_SysRegRead_8d15523f6def058f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_MMFR2_EL1_SysRegRead_8d15523f6def058f el op0 op1 CRn op2 CRm t) := by
  unfold ID_MMFR2_EL1_SysRegRead_8d15523f6def058f
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 el op0 op1 CRn op2 CRm t) := by
  unfold ID_MMFR4_EL1_SysRegRead_f8caea53c1015428
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICV_NMIAR1_EL1_SysRegRead_fc1b7cc86475bbcb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICV_NMIAR1_EL1_SysRegRead_fc1b7cc86475bbcb el op0 op1 CRn op2 CRm t) := by
  unfold ICV_NMIAR1_EL1_SysRegRead_fc1b7cc86475bbcb
  repeat' (first | ks_mrs_step | split)

private theorem kse_MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 el op0 op1 CRn op2 CRm t) := by
  unfold MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_HPPIR1_EL1_SysRegRead_49e183ca83eb8361 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_HPPIR1_EL1_SysRegRead_49e183ca83eb8361 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_HPPIR1_EL1_SysRegRead_49e183ca83eb8361
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP0R_EL1_SysRegRead_4af9bde7d3ab9efe (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegRead_4af9bde7d3ab9efe el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegRead_4af9bde7d3ab9efe
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP0R_EL1_SysRegRead_c718785136d493b9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegRead_c718785136d493b9 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegRead_c718785136d493b9
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP0R_EL1_SysRegRead_51434e4b9d244793 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegRead_51434e4b9d244793 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegRead_51434e4b9d244793
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP0R_EL1_SysRegRead_c5e122be1753fb85 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegRead_c5e122be1753fb85 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegRead_c5e122be1753fb85
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICV_BPR1_EL1_SysRegRead_3b949083543338aa (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICV_BPR1_EL1_SysRegRead_3b949083543338aa el op0 op1 CRn op2 CRm t) := by
  unfold ICV_BPR1_EL1_SysRegRead_3b949083543338aa
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_ISAR2_EL1_SysRegRead_b7383eed8683183b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_ISAR2_EL1_SysRegRead_b7383eed8683183b el op0 op1 CRn op2 CRm t) := by
  unfold ID_ISAR2_EL1_SysRegRead_b7383eed8683183b
  repeat' (first | ks_mrs_step | split)

private theorem kse_AIDR_EL1_SysRegRead_3367279f59657745 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AIDR_EL1_SysRegRead_3367279f59657745 el op0 op1 CRn op2 CRm t) := by
  unfold AIDR_EL1_SysRegRead_3367279f59657745
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_PMR_EL1_SysRegRead_538510958f22076c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_PMR_EL1_SysRegRead_538510958f22076c el op0 op1 CRn op2 CRm t) := by
  unfold ICC_PMR_EL1_SysRegRead_538510958f22076c
  repeat' (first | ks_mrs_step | split)

private theorem kse_RMR_EL1_SysRegRead_9adb359c4ff7cc32 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RMR_EL1_SysRegRead_9adb359c4ff7cc32 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL1_SysRegRead_9adb359c4ff7cc32
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMSCR_EL1_SysRegRead_2d556bc720f0d5f6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMSCR_EL1_SysRegRead_2d556bc720f0d5f6 el op0 op1 CRn op2 CRm t) := by
  unfold SPMSCR_EL1_SysRegRead_2d556bc720f0d5f6
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMICFILTR_EL0_SysRegRead_b736a151969b8c3c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMICFILTR_EL0_SysRegRead_b736a151969b8c3c el op0 op1 CRn op2 CRm t) := by
  unfold PMICFILTR_EL0_SysRegRead_b736a151969b8c3c
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMCNTENSET_EL0_SysRegRead_d76b56a27ec0166e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCNTENSET_EL0_SysRegRead_d76b56a27ec0166e el op0 op1 CRn op2 CRm t) := by
  unfold SPMCNTENSET_EL0_SysRegRead_d76b56a27ec0166e
  repeat' (first | ks_mrs_step | split)

private theorem kse_CNTVCT_EL0_SysRegRead_1d562372e622baf9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTVCT_EL0_SysRegRead_1d562372e622baf9 el op0 op1 CRn op2 CRm t) := by
  unfold CNTVCT_EL0_SysRegRead_1d562372e622baf9
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_HPPIR0_EL1_SysRegRead_03eb902d5ba703ac (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_HPPIR0_EL1_SysRegRead_03eb902d5ba703ac el op0 op1 CRn op2 CRm t) := by
  unfold ICC_HPPIR0_EL1_SysRegRead_03eb902d5ba703ac
  repeat' (first | ks_mrs_step | split)

private theorem kse_CNTHPS_CTL_EL2_SysRegRead_79f3fb88a16d36e6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHPS_CTL_EL2_SysRegRead_79f3fb88a16d36e6 el op0 op1 CRn op2 CRm t) := by
  unfold CNTHPS_CTL_EL2_SysRegRead_79f3fb88a16d36e6
  repeat' (first | ks_mrs_step | split)

private theorem kse_RVBAR_EL2_SysRegRead_4cac2371e78214e1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RVBAR_EL2_SysRegRead_4cac2371e78214e1 el op0 op1 CRn op2 CRm t) := by
  unfold RVBAR_EL2_SysRegRead_4cac2371e78214e1
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43 el op0 op1 CRn op2 CRm t) := by
  unfold PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_BPR0_EL1_SysRegRead_b8c7d452ff7b9c66 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_BPR0_EL1_SysRegRead_b8c7d452ff7b9c66 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_BPR0_EL1_SysRegRead_b8c7d452ff7b9c66
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4
  repeat' (first | ks_mrs_step | split)

private theorem kse_REVIDR_EL1_SysRegRead_ec0a78562653e4de (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (REVIDR_EL1_SysRegRead_ec0a78562653e4de el op0 op1 CRn op2 CRm t) := by
  unfold REVIDR_EL1_SysRegRead_ec0a78562653e4de
  repeat' (first | ks_mrs_step | split)

private theorem kse_FPSR_SysRegRead_f0c8f9b942affbc0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (FPSR_SysRegRead_f0c8f9b942affbc0 el op0 op1 CRn op2 CRm t) := by
  unfold FPSR_SysRegRead_f0c8f9b942affbc0
  repeat' (first | ks_mrs_step | split)

private theorem kse_CNTP_TVAL_EL0_SysRegRead_aa86b862886b57ac (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTP_TVAL_EL0_SysRegRead_aa86b862886b57ac el op0 op1 CRn op2 CRm t) := by
  unfold CNTP_TVAL_EL0_SysRegRead_aa86b862886b57ac
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMICNTR_EL0_SysRegRead_468ebcab1dcb0580 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMICNTR_EL0_SysRegRead_468ebcab1dcb0580 el op0 op1 CRn op2 CRm t) := by
  unfold PMICNTR_EL0_SysRegRead_468ebcab1dcb0580
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b
  repeat' (first | ks_mrs_step | split)

private theorem kse_MIDR_EL1_SysRegRead_5aac357d91bc3b98 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MIDR_EL1_SysRegRead_5aac357d91bc3b98 el op0 op1 CRn op2 CRm t) := by
  unfold MIDR_EL1_SysRegRead_5aac357d91bc3b98
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_RPR_EL1_SysRegRead_ed1234736c835707 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_RPR_EL1_SysRegRead_ed1234736c835707 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_RPR_EL1_SysRegRead_ed1234736c835707
  repeat' (first | ks_mrs_step | split)

private theorem kr_get_FPCR (v : BitVec 64) : KeepsEl0Read (__get_FPCR v) := by
  unfold __get_FPCR
  repeat' (first | kr_step_no_unfold | (ev_head ArmFull.Functions.__IMPDEF_boolean; exact fun _ _ _ => rfl))

private theorem kse_FPCR_SysRegRead_48b824e8174adfc0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (FPCR_SysRegRead_48b824e8174adfc0 el op0 op1 CRn op2 CRm t) := by
  unfold FPCR_SysRegRead_48b824e8174adfc0
  repeat' (first
    | (ev_head Bind.bind; refine kse_bind_read (ksr_of_kr (kr_get_FPCR _)) (fun _ => ?_))
    | ks_mrs_step
    | split)

private theorem kse_CNTHVS_CTL_EL2_SysRegRead_1d2ef372c8b0dab1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHVS_CTL_EL2_SysRegRead_1d2ef372c8b0dab1 el op0 op1 CRn op2 CRm t) := by
  unfold CNTHVS_CTL_EL2_SysRegRead_1d2ef372c8b0dab1
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICH_AP1R_EL2_SysRegRead_6e9c00e7ee655a1c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP1R_EL2_SysRegRead_6e9c00e7ee655a1c el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP1R_EL2_SysRegRead_6e9c00e7ee655a1c
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICH_AP1R_EL2_SysRegRead_30ea39c810423a08 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP1R_EL2_SysRegRead_30ea39c810423a08 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP1R_EL2_SysRegRead_30ea39c810423a08
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICH_AP1R_EL2_SysRegRead_7e396ec20ce46cc8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP1R_EL2_SysRegRead_7e396ec20ce46cc8 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP1R_EL2_SysRegRead_7e396ec20ce46cc8
  repeat' (first | ks_mrs_step | split)

private theorem kse_SDER32_EL2_SysRegRead_6dbf529a9fc6ce3e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SDER32_EL2_SysRegRead_6dbf529a9fc6ce3e el op0 op1 CRn op2 CRm t) := by
  unfold SDER32_EL2_SysRegRead_6dbf529a9fc6ce3e
  repeat' (first | ks_mrs_step | split)

private theorem kse_RVBAR_EL3_SysRegRead_d57b9abefb0ea569 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RVBAR_EL3_SysRegRead_d57b9abefb0ea569 el op0 op1 CRn op2 CRm t) := by
  unfold RVBAR_EL3_SysRegRead_d57b9abefb0ea569
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 el op0 op1 CRn op2 CRm t) := by
  unfold ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICV_IAR0_EL1_SysRegRead_8bcb4b4c3394a634 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICV_IAR0_EL1_SysRegRead_8bcb4b4c3394a634 el op0 op1 CRn op2 CRm t) := by
  unfold ICV_IAR0_EL1_SysRegRead_8bcb4b4c3394a634
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_IGRPEN1_EL1_SysRegRead_91fcd06cccdfe885 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_IGRPEN1_EL1_SysRegRead_91fcd06cccdfe885 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_IGRPEN1_EL1_SysRegRead_91fcd06cccdfe885
  repeat' (first | ks_mrs_step | split)

private theorem kse_MDCCSR_EL0_SysRegRead_01ce581683168bc2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MDCCSR_EL0_SysRegRead_01ce581683168bc2 el op0 op1 CRn op2 CRm t) := by
  unfold MDCCSR_EL0_SysRegRead_01ce581683168bc2
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_8c7e069d9db6465d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_8c7e069d9db6465d el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_8c7e069d9db6465d
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_d29d0353b14cc20b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_d29d0353b14cc20b el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_d29d0353b14cc20b
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_013cb2536335679a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_013cb2536335679a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_013cb2536335679a
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_56d1d9f5e0f84f06 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_56d1d9f5e0f84f06 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_56d1d9f5e0f84f06
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_b7b783651f33ef8d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_b7b783651f33ef8d el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_b7b783651f33ef8d
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_8d4f3607df002a1e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_8d4f3607df002a1e el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_8d4f3607df002a1e
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_87ded94d106ff97e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_87ded94d106ff97e el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_87ded94d106ff97e
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_2199824cc2c1b975 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_2199824cc2c1b975 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_2199824cc2c1b975
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_ca2e4c8f2660e4c2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_ca2e4c8f2660e4c2 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_ca2e4c8f2660e4c2
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_6a3366c40ed33a8b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_6a3366c40ed33a8b el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_6a3366c40ed33a8b
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_9b069b7382cb8ace (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_9b069b7382cb8ace el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_9b069b7382cb8ace
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_67458b6de4d2f083 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_67458b6de4d2f083 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_67458b6de4d2f083
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_2014e793fb76aa0b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_2014e793fb76aa0b el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_2014e793fb76aa0b
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_bdb381032f2d5abe (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_bdb381032f2d5abe el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_bdb381032f2d5abe
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_c542f9553bc934d3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_c542f9553bc934d3 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_c542f9553bc934d3
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILTR_EL0_SysRegRead_2f720274e00b27d8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegRead_2f720274e00b27d8 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegRead_2f720274e00b27d8
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 el op0 op1 CRn op2 CRm t) := by
  unfold ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6
  repeat' (first | ks_mrs_step | split)

private theorem kse_CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 el op0 op1 CRn op2 CRm t) := by
  unfold CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_1e5042e13523fa5d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_1e5042e13523fa5d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_1e5042e13523fa5d
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_4aa6676517b46c9d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_4aa6676517b46c9d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_4aa6676517b46c9d
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_4819f7c1472ce09b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_4819f7c1472ce09b el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_4819f7c1472ce09b
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_cdb3eeaee7600974 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_cdb3eeaee7600974 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_cdb3eeaee7600974
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_34c274725a4c52be (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_34c274725a4c52be el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_34c274725a4c52be
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_ee9d701f728184a3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_ee9d701f728184a3 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_ee9d701f728184a3
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_8fd16782f7a14e94 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_8fd16782f7a14e94 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_8fd16782f7a14e94
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_351735ec7986860c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_351735ec7986860c el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_351735ec7986860c
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_9b50139a1fa842ce (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_9b50139a1fa842ce el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_9b50139a1fa842ce
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGBCR_EL1_SysRegRead_3fab4f560940f3bb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegRead_3fab4f560940f3bb el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegRead_3fab4f560940f3bb
  repeat' (first | ks_mrs_step | split)

theorem kseg_sysRegRead_seg0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegRead__seg0 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg0
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HCR_EL2_SysRegRead_5224f361c75e16cb_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_MMFR2_EL1_SysRegRead_8d15523f6def058f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_MMFR4_EL1_SysRegRead_f8caea53c1015428 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64MMFR2_EL1_SysRegRead_cc8ba5aa21a8fd21 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VTCR_EL2_SysRegRead_f801b4fb3334c4c3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HDFGRTR_EL2_SysRegRead_2c14bf21b897a1bb_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICV_NMIAR1_EL1_SysRegRead_fc1b7cc86475bbcb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_abt_SysRegRead_ced162955bfdf7d0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_7b87e2c873df96d3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_c81d0fe793ef58d2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_f0dfb1b6bea2d67b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_acbe44db6613ec59_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_9bbb7ed062f56571_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_aea95b9712305e61_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_7b5788e0eea7d16d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_5892cb2908346b8f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_4e742d1e920f7e6a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_a618297619bdffa8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_fa3ca488734d3bcc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_77cba5409a6a519d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_6fc0cefa24d83ad7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_699f2fe4ff960178_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_b2fb82f050f6bc86_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegRead_760236e55a89ef60_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDCCINT_EL1_SysRegRead_8ab11d15362084e3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MVFR0_EL1_SysRegRead_dd15ac4d4e4917f3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL2_SysRegRead_b9e6082fd3098e22_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL2_SysRegRead_1719ba3e87a9ae64_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_HPPIR1_EL1_SysRegRead_49e183ca83eb8361 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APIBKeyHi_EL1_SysRegRead_8d14ffa361259fa2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SP_EL2_SysRegRead_d604bd0fb0757c08_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegRead_4af9bde7d3ab9efe el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegRead_c718785136d493b9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegRead_51434e4b9d244793 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegRead_c5e122be1753fb85 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64DFR0_EL1_SysRegRead_2534c3350994a417 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMCFGR_EL1_SysRegRead_3bbfca307eea028a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR2_EL2_SysRegRead_5dd157d2d7e53a90_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR2_EL2_SysRegRead_d12dd160e7a3b2d0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ESR_EL1_SysRegRead_00d45479b3791ebf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ESR_EL1_SysRegRead_a03e2d9d46c81b7f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ESR_EL1_SysRegRead_0503f2c5949dd1a4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICV_BPR1_EL1_SysRegRead_3b949083543338aa el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR_EL3_SysRegRead_0d04522059172f43_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_ISAR2_EL1_SysRegRead_b7383eed8683183b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ALLINT_SysRegRead_ee53c92ec04c7280_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMECR_EL1_SysRegRead_701363aef834edcc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AIDR_EL1_SysRegRead_3367279f59657745 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_PMR_EL1_SysRegRead_538510958f22076c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RMR_EL1_SysRegRead_9adb359c4ff7cc32 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMSCR_EL1_SysRegRead_2d556bc720f0d5f6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMICFILTR_EL0_SysRegRead_b736a151969b8c3c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMCNTENSET_EL0_SysRegRead_d76b56a27ec0166e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTVCT_EL0_SysRegRead_1d562372e622baf9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_HPPIR0_EL1_SysRegRead_03eb902d5ba703ac el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ELR_EL2_SysRegRead_98b7799847de6b3f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ELR_EL2_SysRegRead_cdeb265f6e920d74_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMROOTCR_EL3_SysRegRead_cc1acadd5685fbb1_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHPS_CTL_EL2_SysRegRead_9ed12a041f4d5569_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHPS_CTL_EL2_SysRegRead_79f3fb88a16d36e6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VMECID_A_EL2_SysRegRead_aa29d8316696b535_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RVBAR_EL2_SysRegRead_4cac2371e78214e1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_RL_A_EL3_SysRegRead_50a71cb28bab1988_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HSTR_EL2_SysRegRead_4e780f9f195cb950_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR_EL1_SysRegRead_66ca2d8fc428dd45_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR_EL1_SysRegRead_f6ee03bc53b980dd_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMOVSCLR_EL0_SysRegRead_c99057064f1c4d43 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HAFGRTR_EL2_SysRegRead_b9d391a626b7035e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL3_SysRegRead_dd4204e711df2c15_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_BPR0_EL1_SysRegRead_b8c7d452ff7b9c66 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64DFR1_EL1_SysRegRead_efaff2fa63cea9e4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ACCDATA_EL1_SysRegRead_6deec7bc548bcc31_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIR_EL3_SysRegRead_1dc2ca24d5a22e66_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.OSDLR_EL1_SysRegRead_b4a733586ba54671_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR_EL1_SysRegRead_ce1d601189e8030e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR_EL1_SysRegRead_043383b392ab2b8a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PAN_SysRegRead_ffa7ce033244778f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_REVIDR_EL1_SysRegRead_ec0a78562653e4de el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSSCR_EL1_SysRegRead_a6c1e79f31190a60_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.LORID_EL1_SysRegRead_3eb3572baf1f9d7d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CONTEXTIDR_EL2_SysRegRead_dc0e6b987e373678_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CONTEXTIDR_EL2_SysRegRead_0a5ce1fa99f54107_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TPIDR_EL2_SysRegRead_840081a307f6cade_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_FPSR_SysRegRead_f0c8f9b942affbc0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTP_TVAL_EL0_SysRegRead_aa86b862886b57ac el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTP_TVAL_EL0_SysRegRead_65dd187dcad1babf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64ISAR1_EL1_SysRegRead_5f004fea0c608df9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMICNTR_EL0_SysRegRead_468ebcab1dcb0580 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64MMFR4_EL1_SysRegRead_3578f169e732088b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ACTLR_EL2_SysRegRead_949275ba7f389456_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_EISR_EL2_SysRegRead_b94071bbed7793e6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MIDR_EL1_SysRegRead_5aac357d91bc3b98 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_RPR_EL1_SysRegRead_ed1234736c835707 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  exact kseg_pure_true

theorem kseg_sysRegRead_seg1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegRead__seg1 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg1
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_ELRSR_EL2_SysRegRead_f3283fecb3432702_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VBAR_EL2_SysRegRead_369573c45c9746cf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VBAR_EL2_SysRegRead_025a01f041322eae_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGITR_EL2_SysRegRead_2ac6d936359d43d5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_FPCR_SysRegRead_48b824e8174adfc0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHVS_CTL_EL2_SysRegRead_46708ffedf6618c4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHVS_CTL_EL2_SysRegRead_1d2ef372c8b0dab1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APIAKeyLo_EL1_SysRegRead_7d4296cd57d27a5d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMACCESSR_EL1_SysRegRead_26644746ac7f02e9_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMACCESSR_EL1_SysRegRead_c8d8e0186d23b218_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64PFR1_EL1_SysRegRead_99547bac83e88d23 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64PFR0_EL1_SysRegRead_f36f783e888272fe el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.FAR_EL3_SysRegRead_5f326570429f53a6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP1R_EL2_SysRegRead_6e9c00e7ee655a1c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP1R_EL2_SysRegRead_30ea39c810423a08 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP1R_EL2_SysRegRead_7e396ec20ce46cc8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_AP1R_EL2_SysRegRead_c149792475ac1b5e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SDER32_EL2_SysRegRead_6dbf529a9fc6ce3e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VSTCR_EL2_SysRegRead_15cf4d2aac84d328_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RVBAR_EL3_SysRegRead_d57b9abefb0ea569 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_7d149b7cd797530b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_e9a366e0017307cb_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_4a27b429d70fb026_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_59a2849f7eb3b332_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_0219fbdb2658ca68_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_4c97fc2d1ca8cf1e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_82c544942be55f96_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_9541923a3ae283ea_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_73e30fcdf9fe2edd_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_f925d17f40acee9c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_fda3561b105a2867_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_c0ae6177773c98b2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_dcb2c17a0373111a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_69c766eb655b6bd8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_8418bd2288f058de_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_5646c848d2870ac9_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_7000ac16a0f93cee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_59dd9f25ebd351ac_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_3f5ceece7b1ab633_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_36f90261f51de7a4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_bb81ca0d64a32b78_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_b5f18a055135ef08_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_384f3a84fabf1c68_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_ad118dbfadee9377_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_10cfea5393e5a113_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_ce304be785bc43da_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_d3fed862ea81087f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_b1095a7af5788bf0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_93e122dd4e325251_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_b7a27d9b684d8f1b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMEVCNTSVR_EL1_SysRegRead_f8609d37ac8354cc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_AA64ISAR0_EL1_SysRegRead_bbc5747e80790ed5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMMIR_EL1_SysRegRead_0052425c6ad862e6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICV_IAR0_EL1_SysRegRead_8bcb4b4c3394a634 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_IGRPEN1_EL1_SysRegRead_91fcd06cccdfe885 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GPTBR_EL3_SysRegRead_fe0f38a8cd7c60a9_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MDCCSR_EL0_SysRegRead_01ce581683168bc2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_8c7e069d9db6465d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_d29d0353b14cc20b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_013cb2536335679a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_56d1d9f5e0f84f06 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_b7b783651f33ef8d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_8d4f3607df002a1e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_87ded94d106ff97e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_2199824cc2c1b975 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_ca2e4c8f2660e4c2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_6a3366c40ed33a8b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_9b069b7382cb8ace el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_67458b6de4d2f083 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_2014e793fb76aa0b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_bdb381032f2d5abe el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_c542f9553bc934d3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegRead_2f720274e00b27d8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_MMFR5_EL1_SysRegRead_aa9b432015ad78b6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHV_CVAL_EL2_SysRegRead_7bb539c281c21387_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL3_SysRegRead_b3013f97ed37beea_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_0eb0d62ea2fda071 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_cf52c5b94cb6cfbc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_1e5042e13523fa5d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_25ce85c39c7f6fab el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_4aa6676517b46c9d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_4819f7c1472ce09b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_8ee7203ab64efc9b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_cdb3eeaee7600974 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_92bc7c55fdf9f90f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_34c274725a4c52be el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_ee9d701f728184a3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_8fd16782f7a14e94 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_351735ec7986860c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_dfb30cff5c993bc8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_9b50139a1fa842ce el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegRead_3fab4f560940f3bb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  exact kseg_pure_true

end IsaWitness.Std.UserView.Decode
end
