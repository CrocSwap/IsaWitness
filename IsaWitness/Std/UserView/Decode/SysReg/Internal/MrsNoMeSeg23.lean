/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead05
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead06
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead07
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead08
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead15

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem kse_PMCCFILTR_EL0_SysRegRead_5ac92cf4fcc5c832 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCCFILTR_EL0_SysRegRead_5ac92cf4fcc5c832 el op0 op1 CRn op2 CRm t) := by
  unfold PMCCFILTR_EL0_SysRegRead_5ac92cf4fcc5c832
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICH_AP0R_EL2_SysRegRead_59f0de8946000971 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP0R_EL2_SysRegRead_59f0de8946000971 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP0R_EL2_SysRegRead_59f0de8946000971
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 el op0 op1 CRn op2 CRm t) := by
  unfold ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_ISAR1_EL1_SysRegRead_659998c6404a0adc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_ISAR1_EL1_SysRegRead_659998c6404a0adc el op0 op1 CRn op2 CRm t) := by
  unfold ID_ISAR1_EL1_SysRegRead_659998c6404a0adc
  repeat' (first | ks_mrs_step | split)

private theorem kse_DSPSR_EL0_SysRegRead_e92e924519c42368 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DSPSR_EL0_SysRegRead_e92e924519c42368 el op0 op1 CRn op2 CRm t) := by
  unfold DSPSR_EL0_SysRegRead_e92e924519c42368
  repeat' (first | ks_mrs_step | split)

private theorem kse_RMR_EL2_SysRegRead_0cc9a425a7ab6f44 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RMR_EL2_SysRegRead_0cc9a425a7ab6f44 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL2_SysRegRead_0cc9a425a7ab6f44
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMSELR_EL0_SysRegRead_597778422a5e1e61 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMSELR_EL0_SysRegRead_597778422a5e1e61 el op0 op1 CRn op2 CRm t) := by
  unfold PMSELR_EL0_SysRegRead_597778422a5e1e61
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_CTLR_EL1_SysRegRead_eb1de12df33d5c37 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_CTLR_EL1_SysRegRead_eb1de12df33d5c37 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_CTLR_EL1_SysRegRead_eb1de12df33d5c37
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_d0361acb26713433 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_d0361acb26713433 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_d0361acb26713433
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_d72b4e2f828258be (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_d72b4e2f828258be el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_d72b4e2f828258be
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_433638c7dd5d7f8c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_433638c7dd5d7f8c el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_433638c7dd5d7f8c
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_4309271c5c3f50c2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_4309271c5c3f50c2 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_4309271c5c3f50c2
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_a505a5c15b00753c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_a505a5c15b00753c el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_a505a5c15b00753c
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_51af2efaff004e74 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_51af2efaff004e74 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_51af2efaff004e74
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_b92ce31d6b189d89 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_b92ce31d6b189d89 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_b92ce31d6b189d89
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_811ad3f997f59858 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_811ad3f997f59858 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_811ad3f997f59858
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_c26a621e717d6ec0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_c26a621e717d6ec0 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_c26a621e717d6ec0
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_becf2c3488c0840f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_becf2c3488c0840f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_becf2c3488c0840f
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_310eb78ca3ffcdd5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_310eb78ca3ffcdd5 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_310eb78ca3ffcdd5
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_dc68673c986189cc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_dc68673c986189cc el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_dc68673c986189cc
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_0f60cc3cb4a8e9b3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_0f60cc3cb4a8e9b3 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_0f60cc3cb4a8e9b3
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_3c202af9a88305f9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_3c202af9a88305f9 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_3c202af9a88305f9
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_53e34bafcb1745bf (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_53e34bafcb1745bf el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_53e34bafcb1745bf
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegRead_5f57fc70d1c81668 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegRead_5f57fc70d1c81668 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegRead_5f57fc70d1c81668
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 el op0 op1 CRn op2 CRm t) := by
  unfold ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP1R_EL1_SysRegRead_6535748ba14d930e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegRead_6535748ba14d930e el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegRead_6535748ba14d930e
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP1R_EL1_SysRegRead_5a702399a390f8ec (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegRead_5a702399a390f8ec el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegRead_5a702399a390f8ec
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP1R_EL1_SysRegRead_39371d4468952849 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegRead_39371d4468952849 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegRead_39371d4468952849
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICC_AP1R_EL1_SysRegRead_a0d3f3e1a65fa7f7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegRead_a0d3f3e1a65fa7f7 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegRead_a0d3f3e1a65fa7f7
  repeat' (first | ks_mrs_step | split)

private theorem kse_DAIF_SysRegRead_102c97f1f2780854 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DAIF_SysRegRead_102c97f1f2780854 el op0 op1 CRn op2 CRm t) := by
  unfold DAIF_SysRegRead_102c97f1f2780854
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_53822901bce95688 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_53822901bce95688 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_53822901bce95688
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_1182d540f254acac (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_1182d540f254acac el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_1182d540f254acac
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_0593376102dfa06d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_0593376102dfa06d el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_0593376102dfa06d
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_10f19f05478e0298 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_10f19f05478e0298 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_10f19f05478e0298
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_3152dcccddae7402 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_3152dcccddae7402 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_3152dcccddae7402
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d
  repeat' (first | ks_mrs_step | split)

private theorem kse_CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1 el op0 op1 CRn op2 CRm t) := by
  unfold CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMOVSSET_EL0_SysRegRead_5f97da0caf1e7976 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMOVSSET_EL0_SysRegRead_5f97da0caf1e7976 el op0 op1 CRn op2 CRm t) := by
  unfold SPMOVSSET_EL0_SysRegRead_5f97da0caf1e7976
  repeat' (first | ks_mrs_step | split)

private theorem kse_CNTHP_CVAL_EL2_SysRegRead_ed1c928371f03392 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHP_CVAL_EL2_SysRegRead_ed1c928371f03392 el op0 op1 CRn op2 CRm t) := by
  unfold CNTHP_CVAL_EL2_SysRegRead_ed1c928371f03392
  repeat' (first | ks_mrs_step | split)

private theorem kse_NZCV_SysRegRead_66dd3f91dc048279 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (NZCV_SysRegRead_66dd3f91dc048279 el op0 op1 CRn op2 CRm t) := by
  unfold NZCV_SysRegRead_66dd3f91dc048279
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e el op0 op1 CRn op2 CRm t) := by
  unfold ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_833b4e297c71de6a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_833b4e297c71de6a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_833b4e297c71de6a
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_e7a481429e83f45a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_e7a481429e83f45a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_e7a481429e83f45a
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_6b1045c77e27556f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_6b1045c77e27556f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_6b1045c77e27556f
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_e24de41e0c3b53d0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_e24de41e0c3b53d0 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_e24de41e0c3b53d0
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_957f0f2e2a9b82fd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_957f0f2e2a9b82fd el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_957f0f2e2a9b82fd
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_63f86d87692f2f5f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_63f86d87692f2f5f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_63f86d87692f2f5f
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_c2de0f8c4622eee8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_c2de0f8c4622eee8 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_c2de0f8c4622eee8
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_4176d7bf912de1b6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_4176d7bf912de1b6 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_4176d7bf912de1b6
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_fa3705a120ccce47 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_fa3705a120ccce47 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_fa3705a120ccce47
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_12d4102729189c27 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_12d4102729189c27 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_12d4102729189c27
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_eff783e04019e7d0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_eff783e04019e7d0 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_eff783e04019e7d0
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_a31ff8f9d8fc694e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_a31ff8f9d8fc694e el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_a31ff8f9d8fc694e
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_99a60c759c66512d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_99a60c759c66512d el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_99a60c759c66512d
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_c0cff22e18b46a65 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_c0cff22e18b46a65 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_c0cff22e18b46a65
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_ec65f2c5c1f0aa41 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_ec65f2c5c1f0aa41 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_ec65f2c5c1f0aa41
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMEVTYPER_EL0_SysRegRead_75ed658b96b65c13 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegRead_75ed658b96b65c13 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegRead_75ed658b96b65c13
  repeat' (first | ks_mrs_step | split)

private theorem kse_SMIDR_EL1_SysRegRead_35f7ac0cb705482a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SMIDR_EL1_SysRegRead_35f7ac0cb705482a el op0 op1 CRn op2 CRm t) := by
  unfold SMIDR_EL1_SysRegRead_35f7ac0cb705482a
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMUSERENR_EL0_SysRegRead_4984184853b93fa2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMUSERENR_EL0_SysRegRead_4984184853b93fa2 el op0 op1 CRn op2 CRm t) := by
  unfold PMUSERENR_EL0_SysRegRead_4984184853b93fa2
  repeat' (first | ks_mrs_step | split)

private theorem kse_SVCR_SysRegRead_bfac8039b65bb2b5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SVCR_SysRegRead_bfac8039b65bb2b5 el op0 op1 CRn op2 CRm t) := by
  unfold SVCR_SysRegRead_bfac8039b65bb2b5
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196 el op0 op1 CRn op2 CRm t) := by
  unfold PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196
  repeat' (first | ks_mrs_step | split)

private theorem kse_CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5 el op0 op1 CRn op2 CRm t) := by
  unfold CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMCNTENCLR_EL0_SysRegRead_1114ed6fac10af30 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCNTENCLR_EL0_SysRegRead_1114ed6fac10af30 el op0 op1 CRn op2 CRm t) := by
  unfold SPMCNTENCLR_EL0_SysRegRead_1114ed6fac10af30
  repeat' (first | ks_mrs_step | split)

private theorem kse_RVBAR_EL1_SysRegRead_c839c12def98ebc4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RVBAR_EL1_SysRegRead_c839c12def98ebc4 el op0 op1 CRn op2 CRm t) := by
  unfold RVBAR_EL1_SysRegRead_c839c12def98ebc4
  repeat' (first | ks_mrs_step | split)

private theorem kse_ICV_IAR1_EL1_SysRegRead_e78579ad210f1e05 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICV_IAR1_EL1_SysRegRead_e78579ad210f1e05 el op0 op1 CRn op2 CRm t) := by
  unfold ICV_IAR1_EL1_SysRegRead_e78579ad210f1e05
  repeat' (first | ks_mrs_step | split)

private theorem kse_DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf el op0 op1 CRn op2 CRm t) := by
  unfold DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf
  repeat' (first | ks_mrs_step | split)

private theorem kse_FPEXC32_EL2_SysRegRead_0bed2a86b1b2240d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (FPEXC32_EL2_SysRegRead_0bed2a86b1b2240d el op0 op1 CRn op2 CRm t) := by
  unfold FPEXC32_EL2_SysRegRead_0bed2a86b1b2240d
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_PFR0_EL1_SysRegRead_51a48b3c62008265 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_PFR0_EL1_SysRegRead_51a48b3c62008265 el op0 op1 CRn op2 CRm t) := by
  unfold ID_PFR0_EL1_SysRegRead_51a48b3c62008265
  repeat' (first | ks_mrs_step | split)

private theorem kse_PMCCNTR_EL0_SysRegRead_ec496c5d54ab7b85 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCCNTR_EL0_SysRegRead_ec496c5d54ab7b85 el op0 op1 CRn op2 CRm t) := by
  unfold PMCCNTR_EL0_SysRegRead_ec496c5d54ab7b85
  repeat' (first | ks_mrs_step | split)

private theorem kse_MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 el op0 op1 CRn op2 CRm t) := by
  unfold MVFR1_EL1_SysRegRead_ac66b9abd61faeb2
  repeat' (first | ks_mrs_step | split)

private theorem kse_DLR_EL0_SysRegRead_635696e4f590448d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DLR_EL0_SysRegRead_635696e4f590448d el op0 op1 CRn op2 CRm t) := by
  unfold DLR_EL0_SysRegRead_635696e4f590448d
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 el op0 op1 CRn op2 CRm t) := by
  unfold ID_ISAR0_EL1_SysRegRead_24c5894e067c2865
  repeat' (first | ks_mrs_step | split)

private theorem kse_DCZID_EL0_SysRegRead_9bb2971f34b1558f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DCZID_EL0_SysRegRead_9bb2971f34b1558f el op0 op1 CRn op2 CRm t) := by
  unfold DCZID_EL0_SysRegRead_9bb2971f34b1558f
  repeat' (first | ks_mrs_step | split)

private theorem kse_IFSR32_EL2_SysRegRead_bc5173df6fb29c65 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (IFSR32_EL2_SysRegRead_bc5173df6fb29c65 el op0 op1 CRn op2 CRm t) := by
  unfold IFSR32_EL2_SysRegRead_bc5173df6fb29c65
  repeat' (first | ks_mrs_step | split)

private theorem kse_SPMCR_EL0_SysRegRead_8d094d8673390ddf (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCR_EL0_SysRegRead_8d094d8673390ddf el op0 op1 CRn op2 CRm t) := by
  unfold SPMCR_EL0_SysRegRead_8d094d8673390ddf
  repeat' (first | ks_mrs_step | split)

private theorem kse_ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb el op0 op1 CRn op2 CRm t) := by
  unfold ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb
  repeat' (first | ks_mrs_step | split)

theorem kseg_sysRegRead_seg2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegRead__seg2 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg2
  refine kseg_ite (fun _ => kseg_handler (kse_PMCCFILTR_EL0_SysRegRead_5ac92cf4fcc5c832 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGCLAIMSET_EL1_SysRegRead_e478959c32681458_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMCGCR_EL1_SysRegRead_529e10a6261e7d96_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMCGCR_EL1_SysRegRead_529e10a6261e7d96_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICC_SRE_EL1_SysRegRead_66e16dcbec736265_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PM_SysRegRead_801ea1615b4051f7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP0R_EL2_SysRegRead_59f0de8946000971 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_AP0R_EL2_SysRegRead_5c5dde09d918dae7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CONTEXTIDR_EL1_SysRegRead_c6da578db1984530_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TPIDR_EL1_SysRegRead_cb207f415778832f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_ISAR4_EL1_SysRegRead_b41d0fd5cce0f813 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTVOFF_EL2_SysRegRead_f84a995c7f5f427c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_ISAR1_EL1_SysRegRead_659998c6404a0adc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMUACR_EL1_SysRegRead_ce94146f70da9e11_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DSPSR_EL0_SysRegRead_e92e924519c42368 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ACTLR_EL1_SysRegRead_cc5a0755f0205a72_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RMR_EL2_SysRegRead_0cc9a425a7ab6f44 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VNCR_EL2_SysRegRead_fd49e25478d53eb1_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMINTENCLR_EL1_SysRegRead_fb98bdd5aa053775_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMSELR_EL0_SysRegRead_597778422a5e1e61 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_CTLR_EL1_SysRegRead_eb1de12df33d5c37 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_d0361acb26713433 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_d72b4e2f828258be el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_433638c7dd5d7f8c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_4309271c5c3f50c2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_a505a5c15b00753c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_51af2efaff004e74 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_b92ce31d6b189d89 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_811ad3f997f59858 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_c26a621e717d6ec0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_becf2c3488c0840f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_310eb78ca3ffcdd5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_dc68673c986189cc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_0f60cc3cb4a8e9b3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_3c202af9a88305f9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_53e34bafcb1745bf el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegRead_5f57fc70d1c81668 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_ISAR6_EL1_SysRegRead_c5d967e39ea7cb96 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegRead_6535748ba14d930e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegRead_5a702399a390f8ec el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegRead_39371d4468952849 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegRead_a0d3f3e1a65fa7f7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DAIF_SysRegRead_102c97f1f2780854 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTP_CTL_EL0_SysRegRead_15357e2547a6f65f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_53822901bce95688 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_1182d540f254acac el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_0593376102dfa06d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_10f19f05478e0298 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_3152dcccddae7402 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGITR2_EL2_SysRegRead_9589905774d1f5d8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHV_TVAL_EL2_SysRegRead_42829873ebd7042d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHV_TVAL_EL2_SysRegRead_131a29f8b5d31ce1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_irq_SysRegRead_3f8614ad01700094_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMOVSSET_EL0_SysRegRead_5f97da0caf1e7976 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_MISR_EL2_SysRegRead_c4aa5214cb9e1506_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHP_CVAL_EL2_SysRegRead_5a841847b0720163_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHP_CVAL_EL2_SysRegRead_ed1c928371f03392 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CSSELR_EL1_SysRegRead_5913225fc951e4d2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PFAR_EL2_SysRegRead_b491a80fcabf31ea_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MFAR_EL3_SysRegRead_6520d659502d749b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_EL2_SysRegRead_f8dd5a5a3ce06a92_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_EL2_SysRegRead_c62428913c72a08e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR_EL1_SysRegRead_906af64cf526e3f6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR_EL1_SysRegRead_3c972cf7b788a8a1_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR2_EL1_SysRegRead_e0ec1b448b49d808_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  exact kseg_pure_true

theorem kseg_sysRegRead_seg3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegRead__seg3 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg3
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR2_EL1_SysRegRead_90cdeb4a4ee1955f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APDAKeyLo_EL1_SysRegRead_da997907626beb36_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ISR_EL1_SysRegRead_9452dc797f0bae53_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_NZCV_SysRegRead_66dd3f91dc048279 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_ISAR3_EL1_SysRegRead_e32f388e1b8f6c5e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR1_EL1_SysRegRead_3cf8f86fbb276328_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR1_EL1_SysRegRead_00f51d0e1b73738c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMCCNTSVR_EL1_SysRegRead_1c4e4329b1d511c2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECIDR_EL2_SysRegRead_22d6791638dc141a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_833b4e297c71de6a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_e7a481429e83f45a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_6b1045c77e27556f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_e24de41e0c3b53d0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_957f0f2e2a9b82fd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_63f86d87692f2f5f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_c2de0f8c4622eee8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_4176d7bf912de1b6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_fa3705a120ccce47 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_12d4102729189c27 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_eff783e04019e7d0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_a31ff8f9d8fc694e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_99a60c759c66512d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_c0cff22e18b46a65 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_ec65f2c5c1f0aa41 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegRead_75ed658b96b65c13 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMINTENSET_EL1_SysRegRead_84b31efb21c9f5ab_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SMIDR_EL1_SysRegRead_35f7ac0cb705482a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGWTR_EL2_SysRegRead_efd0bbb67b091b14_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SMPRI_EL1_SysRegRead_ce73dae3ecbf18f6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMUSERENR_EL0_SysRegRead_4984184853b93fa2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SVCR_SysRegRead_bfac8039b65bb2b5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR2_EL2_SysRegRead_4e11a5aa656bf495_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMOVSSET_EL0_SysRegRead_6d3f79f9beba4196 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR2_EL2_SysRegRead_c6e17744cc03d54f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR2_EL2_SysRegRead_0f9ce6311b1205f6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHVS_CVAL_EL2_SysRegRead_e87d470dc26af07a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR_EL3_SysRegRead_6ae2b7096922ae74_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VBAR_EL1_SysRegRead_f248fbb25db37a7b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR0_EL3_SysRegRead_2d1994fbdbde12d8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTFRQ_EL0_SysRegRead_aed619ec0d882dc5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMCNTENCLR_EL0_SysRegRead_1114ed6fac10af30 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RVBAR_EL1_SysRegRead_c839c12def98ebc4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR1_EL2_SysRegRead_a12c342eb9f7885a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ELR_EL1_SysRegRead_a79af82b86a9e639_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_A0_EL2_SysRegRead_d1ae9fcf467da39c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICV_IAR1_EL1_SysRegRead_e78579ad210f1e05 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CPACR_EL1_SysRegRead_3ecedf6fe7690be4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CPACR_EL1_SysRegRead_00e702278c481e13_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGDTRRX_EL0_SysRegRead_54d73d4619fa5dbf el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL1_SysRegRead_4e2353406e7396e0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_EL1_SysRegRead_563abdf3a232cd99_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_FPEXC32_EL2_SysRegRead_0bed2a86b1b2240d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR2_EL2_SysRegRead_88d9ce00117fb633_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR2_EL2_SysRegRead_64c24db4df3eb258_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDSCR_EL1_SysRegRead_cf631f2b4ddd25e0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR_EL3_SysRegRead_3a3602f6f0c9e03f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSel_SysRegRead_40cc9773567bb9cf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_fiq_SysRegRead_efae9f97878743e3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_P0_EL2_SysRegRead_63d80c0de4f28c1a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GPCCR_EL3_SysRegRead_709f878e2648a87d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_PFR0_EL1_SysRegRead_51a48b3c62008265 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMCCNTR_EL0_SysRegRead_ec496c5d54ab7b85 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MVFR1_EL1_SysRegRead_ac66b9abd61faeb2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DLR_EL0_SysRegRead_635696e4f590448d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HDFGWTR2_EL2_SysRegRead_5781127e61739817_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR2_EL1_SysRegRead_c832348f3796463e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_ISAR0_EL1_SysRegRead_24c5894e067c2865 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTPOFF_EL2_SysRegRead_bfece51207f46d78_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR0_EL1_SysRegRead_859cbb0383226d9f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR0_EL1_SysRegRead_58d465b1f7d8b040_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DCZID_EL0_SysRegRead_9bb2971f34b1558f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VSTTBR_EL2_SysRegRead_5dcb8c3ead41869d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TRFCR_EL2_SysRegRead_adc3a07d7fc07643_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TRFCR_EL2_SysRegRead_3507a58ffe771821_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHP_CTL_EL2_SysRegRead_fc0ab47b2d1292cd_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHVS_TVAL_EL2_SysRegRead_7b30facaa926411e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHP_TVAL_EL2_SysRegRead_ddcf2e9dd3ff2611_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMACCESSR_EL2_SysRegRead_aebb0159a0970aae_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHCTL_EL2_SysRegRead_25bfe781a33503e5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHCTL_EL2_SysRegRead_c39dc9ffb55dc488_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMICNTSVR_EL1_SysRegRead_1ebf8763b2140fc4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDRAR_EL1_SysRegRead_9bbd6b527037e7d1_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.OSDTRRX_EL1_SysRegRead_ed7388c985c3d430_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PFAR_EL1_SysRegRead_edf49fc5ee95c8c2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PFAR_EL1_SysRegRead_648f6bc41e720a7a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_IFSR32_EL2_SysRegRead_bc5173df6fb29c65 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.FAR_EL2_SysRegRead_49254d82e8554d12_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.FAR_EL2_SysRegRead_7a873e0d64ef42a5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMCR_EL0_SysRegRead_8d094d8673390ddf el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMINTENCLR_EL1_SysRegRead_6d6d9e36e779f16f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICC_IGRPEN1_EL3_SysRegRead_36d699c35dbd8f69_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.S2PIR_EL2_SysRegRead_2ac98b74605e5456_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ID_MMFR1_EL1_SysRegRead_5bc0d8918ab34ceb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  exact kseg_pure_true

end IsaWitness.Std.UserView.Decode
end
