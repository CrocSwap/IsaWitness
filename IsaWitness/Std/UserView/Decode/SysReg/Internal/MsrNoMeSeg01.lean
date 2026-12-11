/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite00
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite01
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite02
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite03
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite04

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem kse_ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_AP0R_EL1_SysRegWrite_7622c42003c1547b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP0R_EL1_SysRegWrite_7622c42003c1547b el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP0R_EL1_SysRegWrite_7622c42003c1547b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICV_BPR1_EL1_SysRegWrite_cf350ee97c59e5e0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICV_BPR1_EL1_SysRegWrite_cf350ee97c59e5e0 el op0 op1 CRn op2 CRm t) := by
  unfold ICV_BPR1_EL1_SysRegWrite_cf350ee97c59e5e0
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e el op0 op1 CRn op2 CRm t) := by
  unfold ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICV_EOIR1_EL1_SysRegWrite_a2fbace49f2a9362 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICV_EOIR1_EL1_SysRegWrite_a2fbace49f2a9362 el op0 op1 CRn op2 CRm t) := by
  unfold ICV_EOIR1_EL1_SysRegWrite_a2fbace49f2a9362
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMSCR_EL1_SysRegWrite_ad1ae69a7d554d65 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMSCR_EL1_SysRegWrite_ad1ae69a7d554d65 el op0 op1 CRn op2 CRm t) := by
  unfold SPMSCR_EL1_SysRegWrite_ad1ae69a7d554d65
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d el op0 op1 CRn op2 CRm t) := by
  unfold PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e el op0 op1 CRn op2 CRm t) := by
  unfold SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 el op0 op1 CRn op2 CRm t) := by
  unfold CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e el op0 op1 CRn op2 CRm t) := by
  unfold PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_BPR0_EL1_SysRegWrite_4ea118667d9d50cd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_BPR0_EL1_SysRegWrite_4ea118667d9d50cd el op0 op1 CRn op2 CRm t) := by
  unfold ICC_BPR0_EL1_SysRegWrite_4ea118667d9d50cd
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_FPSR_SysRegWrite_d0a803d1b7d0c76d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (FPSR_SysRegWrite_d0a803d1b7d0c76d el op0 op1 CRn op2 CRm t) := by
  unfold FPSR_SysRegWrite_d0a803d1b7d0c76d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e el op0 op1 CRn op2 CRm t) := by
  unfold CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553 el op0 op1 CRn op2 CRm t) := by
  unfold PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c el op0 op1 CRn op2 CRm t) := by
  unfold ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_FPCR_SysRegWrite_b4b7f4f4f63e39e4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (FPCR_SysRegWrite_b4b7f4f4f63e39e4 el op0 op1 CRn op2 CRm t) := by
  unfold FPCR_SysRegWrite_b4b7f4f4f63e39e4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c el op0 op1 CRn op2 CRm t) := by
  unfold CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICH_AP1R_EL2_SysRegWrite_20248cc458e10785 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP1R_EL2_SysRegWrite_20248cc458e10785 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP1R_EL2_SysRegWrite_20248cc458e10785
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_DIR_EL1_SysRegWrite_956e5112d301f88c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_DIR_EL1_SysRegWrite_956e5112d301f88c el op0 op1 CRn op2 CRm t) := by
  unfold ICC_DIR_EL1_SysRegWrite_956e5112d301f88c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SDER32_EL2_SysRegWrite_cf03546943dc260a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SDER32_EL2_SysRegWrite_cf03546943dc260a el op0 op1 CRn op2 CRm t) := by
  unfold SDER32_EL2_SysRegWrite_cf03546943dc260a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab el op0 op1 CRn op2 CRm t) := by
  unfold CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_ffc42f78aa082453 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_ffc42f78aa082453 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_ffc42f78aa082453
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_ded364def59ffa88 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_ded364def59ffa88 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_ded364def59ffa88
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_1e501456d6155d4d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_1e501456d6155d4d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_1e501456d6155d4d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBCR_EL1_SysRegWrite_6dec972069cd8973 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBCR_EL1_SysRegWrite_6dec972069cd8973 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBCR_EL1_SysRegWrite_6dec972069cd8973
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMCCFILTR_EL0_SysRegWrite_458a865c1359047a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCCFILTR_EL0_SysRegWrite_458a865c1359047a el op0 op1 CRn op2 CRm t) := by
  unfold PMCCFILTR_EL0_SysRegWrite_458a865c1359047a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0 el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a el op0 op1 CRn op2 CRm t) := by
  unfold ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DSPSR_EL0_SysRegWrite_2829d14e4c67df55 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DSPSR_EL0_SysRegWrite_2829d14e4c67df55 el op0 op1 CRn op2 CRm t) := by
  unfold DSPSR_EL0_SysRegWrite_2829d14e4c67df55
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_RMR_EL2_SysRegWrite_fb0b01388c042301 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RMR_EL2_SysRegWrite_fb0b01388c042301 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL2_SysRegWrite_fb0b01388c042301
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMSELR_EL0_SysRegWrite_e127f02e29e8e39d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMSELR_EL0_SysRegWrite_e127f02e29e8e39d el op0 op1 CRn op2 CRm t) := by
  unfold PMSELR_EL0_SysRegWrite_e127f02e29e8e39d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b el op0 op1 CRn op2 CRm t) := by
  unfold ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DAIF_SysRegWrite_523f21b562245414 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DAIF_SysRegWrite_523f21b562245414 el op0 op1 CRn op2 CRm t) := by
  unfold DAIF_SysRegWrite_523f21b562245414
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_9af53f393498a306 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_9af53f393498a306 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_9af53f393498a306
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_09863871a70add8c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_09863871a70add8c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_09863871a70add8c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_984883ae00534017 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_984883ae00534017 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_984883ae00534017
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27
  repeat' (first | ks_step_no_unfold | split)

theorem kseg_sysRegWrite_seg0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg0 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg0
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HCR_EL2_SysRegWrite_f7613e1ff35a2f03_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VTCR_EL2_SysRegWrite_087e5f2e2721566e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HDFGRTR_EL2_SysRegWrite_3a295a56b6f65626_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_abt_SysRegWrite_fcfb847bea953cff_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_af9b8f005bb45cf2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_3b6fa0a247977dad_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_7f74a03659a9be73_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_ada04edc200eb7de_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_377d2c4427bc7a74_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_fd7b4774b600f5ba_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_3b8d5d6ae4931c55_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_d4cc97ca4abc2b38_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_1726583f5c5d911a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_899098384db50f2b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_8674efc2931dff61_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_60f29686bdc4ef5f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_3ca439f034b85455_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_ce3f5174c2a18c3b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_88b3b2552632aea7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_LR_EL2_SysRegWrite_8e2173d5288ec9f6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDCCINT_EL1_SysRegWrite_fbfdab04982e8c96_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL2_SysRegWrite_18f30a52eaaac96f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL2_SysRegWrite_d9d23429c1d08a8f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APIBKeyHi_EL1_SysRegWrite_0d10c61af3148541_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SP_EL2_SysRegWrite_ff905d2134243823_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegWrite_a8bec11c8e53045a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegWrite_2e8737fdf3d4b8b5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegWrite_1d272226dc8d2255 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP0R_EL1_SysRegWrite_7622c42003c1547b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR2_EL2_SysRegWrite_61260f52329ef360_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR2_EL2_SysRegWrite_c04bf19f053d56ef_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ESR_EL1_SysRegWrite_2d18d2815288c81b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ESR_EL1_SysRegWrite_c81bcd0055a15f7e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ESR_EL1_SysRegWrite_2e8be6fdfdb29f96_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICV_BPR1_EL1_SysRegWrite_cf350ee97c59e5e0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR_EL3_SysRegWrite_7cd20b115677d482_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ALLINT_SysRegWrite_28e93c037c43b390_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMECR_EL1_SysRegWrite_bfd14cc2e39e3a19_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICV_EOIR1_EL1_SysRegWrite_a2fbace49f2a9362 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMSCR_EL1_SysRegWrite_ad1ae69a7d554d65 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.OSLAR_EL1_SysRegWrite_749a6107662da2a0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMICFILTR_EL0_SysRegWrite_b4d38d797e58f97d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMCNTENSET_EL0_SysRegWrite_104b4f6a92dff98e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ELR_EL2_SysRegWrite_428ab6f83a3c959c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ELR_EL2_SysRegWrite_9fa5a0aa6e6a37d8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMROOTCR_EL3_SysRegWrite_0baeba57352c9f52_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHPS_CTL_EL2_SysRegWrite_c59654dd3579a2a6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VMECID_A_EL2_SysRegWrite_d4d52ce2ee2e86c2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_RL_A_EL3_SysRegWrite_be910360ddec275a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HSTR_EL2_SysRegWrite_bdeca187ad74c419_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR_EL1_SysRegWrite_544016ebf1c83382_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR_EL1_SysRegWrite_853552cc3b84fd15_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMOVSCLR_EL0_SysRegWrite_2d0f89aad45ee87e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HAFGRTR_EL2_SysRegWrite_9a7efd61edbaec8c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL3_SysRegWrite_09c8bd91786b4cc2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_BPR0_EL1_SysRegWrite_4ea118667d9d50cd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ACCDATA_EL1_SysRegWrite_8e0ffec0877851f7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIR_EL3_SysRegWrite_159b4ed98919a7a7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.OSDLR_EL1_SysRegWrite_3d852917a7f252a5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR_EL1_SysRegWrite_1f16cf8f72a09413_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PAN_SysRegWrite_2264c0f921011765_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSSCR_EL1_SysRegWrite_13422cd11e2f6998_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CONTEXTIDR_EL2_SysRegWrite_8c6e5eeae39e62ee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CONTEXTIDR_EL2_SysRegWrite_ba4861401c41da1a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TPIDR_EL2_SysRegWrite_6e0625002baa042c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_FPSR_SysRegWrite_d0a803d1b7d0c76d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTP_TVAL_EL0_SysRegWrite_4aac8466b90febf7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMICNTR_EL0_SysRegWrite_3dd1bd64ab0b0553 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ACTLR_EL2_SysRegWrite_55fae67ae0a6faf2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VBAR_EL2_SysRegWrite_89ae3d074e337e2e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VBAR_EL2_SysRegWrite_58cf9956b761a13c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGITR_EL2_SysRegWrite_11b3edecdb0dbac6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_SGI0R_EL1_SysRegWrite_97ea36eebda9c84c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_FPCR_SysRegWrite_b4b7f4f4f63e39e4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHVS_CTL_EL2_SysRegWrite_9787f6cf7c77decc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APIAKeyLo_EL1_SysRegWrite_19be32b7aee48c9e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMACCESSR_EL1_SysRegWrite_f6ec7d62f3c86b85_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMACCESSR_EL1_SysRegWrite_6eda6cd61ef5c926_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.FAR_EL3_SysRegWrite_d150ecea5bb2beb8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP1R_EL2_SysRegWrite_20248cc458e10785 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_AP1R_EL2_SysRegWrite_d831d83b4ca8a5a2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_DIR_EL1_SysRegWrite_956e5112d301f88c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SDER32_EL2_SysRegWrite_cf03546943dc260a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VSTCR_EL2_SysRegWrite_9398e11d9c39d020_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_IGRPEN1_EL1_SysRegWrite_a249f92f5cac95a3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  exact kseg_pure_true

theorem kseg_sysRegWrite_seg1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg1 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg1
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GPTBR_EL3_SysRegWrite_6f7a8066a1cb6176_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_6ac937d3ce7c080c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_63ddc3864e8582ee el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_20aefd1cb9d1a5ad el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_d5a6ac5fd18a3308 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_88a821bdd88ae64a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_299c129e3abe1407 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_c7152a5fedd83db1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_f1320088845e7cb6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_437d4622cabaa331 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_7801b81c1b7fe92f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_c6614df2d5b55f51 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_ecb12bf267c7f798 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_182705557e8ea81d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_800cff4b7bbd47cd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_34f238c7595c6e75 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILTR_EL0_SysRegWrite_e6a6baf23bbccd94 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHV_CVAL_EL2_SysRegWrite_a0eabf75b26da37c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL3_SysRegWrite_3f52a3edf2b13467_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_2d22fdf5e1f2ca10 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_ffc42f78aa082453 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_5aacf61e65fbc833 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_ffdc1fc8f6c7fc45 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_61c83a14b45e16e7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_35bdee83adebd0e9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_88fc06956ff9a27d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_5dfc64a898404c6e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_8f8afc10abdec5e5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_02aee1e0e30b8f1d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_061098b9cf5c8fa1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_ff386e82c1b05d03 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_744b1c8f0dd2fb3d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_ded364def59ffa88 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_1e501456d6155d4d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBCR_EL1_SysRegWrite_6dec972069cd8973 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMCCFILTR_EL0_SysRegWrite_458a865c1359047a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGCLAIMSET_EL1_SysRegWrite_ebe44f0b96496255_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICC_SRE_EL1_SysRegWrite_b4fd95205f21b2e7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PM_SysRegWrite_b080c52627d6ad22_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_AP0R_EL2_SysRegWrite_78fe7c56d4742066_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CONTEXTIDR_EL1_SysRegWrite_dd8dc6c6937913e2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TPIDR_EL1_SysRegWrite_be51f1ab4eeaabd3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTVOFF_EL2_SysRegWrite_926108484bd738bb_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMUACR_EL1_SysRegWrite_5979643cbbbcd74b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DSPSR_EL0_SysRegWrite_2829d14e4c67df55 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ACTLR_EL1_SysRegWrite_7b28af04d67b98b9_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RMR_EL2_SysRegWrite_fb0b01388c042301 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VNCR_EL2_SysRegWrite_4acc113d8c83cbf3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMINTENCLR_EL1_SysRegWrite_8264587bba34a8f7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMSELR_EL0_SysRegWrite_e127f02e29e8e39d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_CTLR_EL1_SysRegWrite_6b2222909cfe4181 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_69501ae43204dc12 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_a4da6c90289f656a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_229ceb05708f41b3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_15fbb8b13e7509b3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_7e2235d697a1476e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_2b5e3e8ebfdd2403 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_2a7524fd36300597 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_50419316a0793567 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_fc59638a1eed5ceb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_cb01e2f00db2e33f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_b606553f5e3a24b1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_3d2d295e35e201a9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_e72797af60944ed4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_3d27f26840346448 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_4603ea69874f5bc4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVFILT2R_EL0_SysRegWrite_f8ad05ef8935cee4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegWrite_a8824fb00a7f4207 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegWrite_27852b8ac573cdcd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegWrite_0d9519f401c9d3ae el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_AP1R_EL1_SysRegWrite_58ad13edd90bb69b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DAIF_SysRegWrite_523f21b562245414 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTP_CTL_EL0_SysRegWrite_6000d5c756b25763_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_dd76d9177614ce63 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_02fb1d66fa57255c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_9af53f393498a306 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_728c6036c90b35ce el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_ae5d8b12796ab9e6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_86cfe4162e1d3fcf el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_87d6d2e24b5727f8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_320d265a2d23e0ba el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_9bc9d4832692907c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_77c9154118b31c0b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_09863871a70add8c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_7838a7b85145fa49 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_984883ae00534017 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_ff8724b529749d0c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_85d1907975c67ab9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_25e19c40a7659e27 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  exact kseg_pure_true

end IsaWitness.Std.UserView.Decode
end
