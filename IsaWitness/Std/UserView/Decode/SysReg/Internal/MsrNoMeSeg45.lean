/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite08
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite09
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite11
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite12

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem kse_DACR32_EL2_SysRegWrite_94b89018206732e0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DACR32_EL2_SysRegWrite_94b89018206732e0 el op0 op1 CRn op2 CRm t) := by
  unfold DACR32_EL2_SysRegWrite_94b89018206732e0
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_ASGI1R_EL1_SysRegWrite_588d10b57224783c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_ASGI1R_EL1_SysRegWrite_588d10b57224783c el op0 op1 CRn op2 CRm t) := by
  unfold ICC_ASGI1R_EL1_SysRegWrite_588d10b57224783c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SSBS_SysRegWrite_9913e9eaee3498e8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SSBS_SysRegWrite_9913e9eaee3498e8 el op0 op1 CRn op2 CRm t) := by
  unfold SSBS_SysRegWrite_9913e9eaee3498e8
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_RMR_EL3_SysRegWrite_d2303115883d7964 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (RMR_EL3_SysRegWrite_d2303115883d7964 el op0 op1 CRn op2 CRm t) := by
  unfold RMR_EL3_SysRegWrite_d2303115883d7964
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SCXTNUM_EL0_SysRegWrite_9142402a828d0db8 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SCXTNUM_EL0_SysRegWrite_9142402a828d0db8 el op0 op1 CRn op2 CRm t) := by
  unfold SCXTNUM_EL0_SysRegWrite_9142402a828d0db8
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_TPIDR2_EL0_SysRegWrite_6f661a4b0c2ce1c0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (TPIDR2_EL0_SysRegWrite_6f661a4b0c2ce1c0 el op0 op1 CRn op2 CRm t) := by
  unfold TPIDR2_EL0_SysRegWrite_6f661a4b0c2ce1c0
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMCR_EL0_SysRegWrite_2f94c2f617db2cff (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCR_EL0_SysRegWrite_2f94c2f617db2cff el op0 op1 CRn op2 CRm t) := by
  unfold PMCR_EL0_SysRegWrite_2f94c2f617db2cff
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_8ab800439a780c49 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_8ab800439a780c49 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_8ab800439a780c49
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_be305c61a9d21074 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_be305c61a9d21074 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_be305c61a9d21074
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_e5c1db8ac0393d51 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_e5c1db8ac0393d51 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_e5c1db8ac0393d51
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_73acab900a26c809 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_73acab900a26c809 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_73acab900a26c809
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_08629c5414f88eb2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_08629c5414f88eb2 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_08629c5414f88eb2
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_9c9ce3a923ecf708 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_9c9ce3a923ecf708 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_9c9ce3a923ecf708
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_27dc77fd10e2aefe (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_27dc77fd10e2aefe el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_27dc77fd10e2aefe
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_b2918213479c6eeb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_b2918213479c6eeb el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_b2918213479c6eeb
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_824f3bcfe3c44081 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_824f3bcfe3c44081 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_824f3bcfe3c44081
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_10b130ab758fd16f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_10b130ab758fd16f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_10b130ab758fd16f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_5ea3d20a15000ec4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_5ea3d20a15000ec4 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_5ea3d20a15000ec4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_07ced952b9f9c26f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_07ced952b9f9c26f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_07ced952b9f9c26f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_00cca0c3f5f0c589 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_00cca0c3f5f0c589 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_00cca0c3f5f0c589
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_3653857cd3f8b570 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_3653857cd3f8b570 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_3653857cd3f8b570
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_4e419851d7f8c37f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_4e419851d7f8c37f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_4e419851d7f8c37f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVCNTR_EL0_SysRegWrite_2ea680a33713cf5f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVCNTR_EL0_SysRegWrite_2ea680a33713cf5f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVCNTR_EL0_SysRegWrite_2ea680a33713cf5f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMCNTENCLR_EL0_SysRegWrite_a090684957c3346b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCNTENCLR_EL0_SysRegWrite_a090684957c3346b el op0 op1 CRn op2 CRm t) := by
  unfold PMCNTENCLR_EL0_SysRegWrite_a090684957c3346b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SDER32_EL3_SysRegWrite_b1dc0570bf04f2cb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SDER32_EL3_SysRegWrite_b1dc0570bf04f2cb el op0 op1 CRn op2 CRm t) := by
  unfold SDER32_EL3_SysRegWrite_b1dc0570bf04f2cb
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGDTR_EL0_SysRegWrite_a660c15660434176 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGDTR_EL0_SysRegWrite_a660c15660434176 el op0 op1 CRn op2 CRm t) := by
  unfold DBGDTR_EL0_SysRegWrite_a660c15660434176
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICV_EOIR0_EL1_SysRegWrite_4d99677932f49dc7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICV_EOIR0_EL1_SysRegWrite_4d99677932f49dc7 el op0 op1 CRn op2 CRm t) := by
  unfold ICV_EOIR0_EL1_SysRegWrite_4d99677932f49dc7
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_TPIDR_EL0_SysRegWrite_0cc7097850c46a2a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (TPIDR_EL0_SysRegWrite_0cc7097850c46a2a el op0 op1 CRn op2 CRm t) := by
  unfold TPIDR_EL0_SysRegWrite_0cc7097850c46a2a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGVCR32_EL2_SysRegWrite_2027ba18d0bb0f7c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGVCR32_EL2_SysRegWrite_2027ba18d0bb0f7c el op0 op1 CRn op2 CRm t) := by
  unfold DBGVCR32_EL2_SysRegWrite_2027ba18d0bb0f7c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_POR_EL0_SysRegWrite_ebaa371431c9b104 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (POR_EL0_SysRegWrite_ebaa371431c9b104 el op0 op1 CRn op2 CRm t) := by
  unfold POR_EL0_SysRegWrite_ebaa371431c9b104
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t) := by
  unfold PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_ICC_SGI1R_EL1_SysRegWrite_bd688469b6075cd1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (ICC_SGI1R_EL1_SysRegWrite_bd688469b6075cd1 el op0 op1 CRn op2 CRm t) := by
  unfold ICC_SGI1R_EL1_SysRegWrite_bd688469b6075cd1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMSELR_EL0_SysRegWrite_3811b80bc21b4614 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMSELR_EL0_SysRegWrite_3811b80bc21b4614 el op0 op1 CRn op2 CRm t) := by
  unfold SPMSELR_EL0_SysRegWrite_3811b80bc21b4614
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DIT_SysRegWrite_cb82290c1722296d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DIT_SysRegWrite_cb82290c1722296d el op0 op1 CRn op2 CRm t) := by
  unfold DIT_SysRegWrite_cb82290c1722296d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_29714f88a060e4b6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_29714f88a060e4b6 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_29714f88a060e4b6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_852dfd64d8177f24 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_852dfd64d8177f24 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_852dfd64d8177f24
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_55cdacc69a298806 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_55cdacc69a298806 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_55cdacc69a298806
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_d9115397654925c1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_d9115397654925c1 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_d9115397654925c1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGBVR_EL1_SysRegWrite_fd95b8925256c672 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGBVR_EL1_SysRegWrite_fd95b8925256c672 el op0 op1 CRn op2 CRm t) := by
  unfold DBGBVR_EL1_SysRegWrite_fd95b8925256c672
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM2_EL2_SysRegWrite_8d820331d39fc415 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM2_EL2_SysRegWrite_8d820331d39fc415 el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM2_EL2_SysRegWrite_8d820331d39fc415
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM6_EL2_SysRegWrite_f9f217fcedaa8488 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM6_EL2_SysRegWrite_f9f217fcedaa8488 el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM6_EL2_SysRegWrite_f9f217fcedaa8488
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM5_EL2_SysRegWrite_6fb2fa1ed08eede5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM5_EL2_SysRegWrite_6fb2fa1ed08eede5 el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM5_EL2_SysRegWrite_6fb2fa1ed08eede5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMHCR_EL2_SysRegWrite_f33f1b3939841d4d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMHCR_EL2_SysRegWrite_f33f1b3939841d4d el op0 op1 CRn op2 CRm t) := by
  unfold MPAMHCR_EL2_SysRegWrite_f33f1b3939841d4d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM7_EL2_SysRegWrite_4cef9a0deb73daae (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM7_EL2_SysRegWrite_4cef9a0deb73daae el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM7_EL2_SysRegWrite_4cef9a0deb73daae
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAM2_EL2_SysRegWrite_50b38ada04e4d75f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAM2_EL2_SysRegWrite_50b38ada04e4d75f el op0 op1 CRn op2 CRm t) := by
  unfold MPAM2_EL2_SysRegWrite_50b38ada04e4d75f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAM2_EL2_SysRegWrite_00c9bb10273a16c2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAM2_EL2_SysRegWrite_00c9bb10273a16c2 el op0 op1 CRn op2 CRm t) := by
  unfold MPAM2_EL2_SysRegWrite_00c9bb10273a16c2
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM1_EL2_SysRegWrite_b3375ea335a1385f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM1_EL2_SysRegWrite_b3375ea335a1385f el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM1_EL2_SysRegWrite_b3375ea335a1385f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM0_EL2_SysRegWrite_207148c31e856fe4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM0_EL2_SysRegWrite_207148c31e856fe4 el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM0_EL2_SysRegWrite_207148c31e856fe4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM3_EL2_SysRegWrite_021494dfdc0c0bfb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM3_EL2_SysRegWrite_021494dfdc0c0bfb el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM3_EL2_SysRegWrite_021494dfdc0c0bfb
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAM0_EL1_SysRegWrite_20837bf9c61cd88e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAM0_EL1_SysRegWrite_20837bf9c61cd88e el op0 op1 CRn op2 CRm t) := by
  unfold MPAM0_EL1_SysRegWrite_20837bf9c61cd88e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMSM_EL1_SysRegWrite_2a763b1f04834a78 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMSM_EL1_SysRegWrite_2a763b1f04834a78 el op0 op1 CRn op2 CRm t) := by
  unfold MPAMSM_EL1_SysRegWrite_2a763b1f04834a78
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPM4_EL2_SysRegWrite_b24395e23de9de27 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPM4_EL2_SysRegWrite_b24395e23de9de27 el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPM4_EL2_SysRegWrite_b24395e23de9de27
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAM1_EL1_SysRegWrite_6fc49ea36a62b2f9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAM1_EL1_SysRegWrite_6fc49ea36a62b2f9 el op0 op1 CRn op2 CRm t) := by
  unfold MPAM1_EL1_SysRegWrite_6fc49ea36a62b2f9
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_MPAMVPMV_EL2_SysRegWrite_b8922db9c7895ed5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (MPAMVPMV_EL2_SysRegWrite_b8922db9c7895ed5 el op0 op1 CRn op2 CRm t) := by
  unfold MPAMVPMV_EL2_SysRegWrite_b8922db9c7895ed5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_TCO_SysRegWrite_ad1525aaa3fbe60d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (TCO_SysRegWrite_ad1525aaa3fbe60d el op0 op1 CRn op2 CRm t) := by
  unfold TCO_SysRegWrite_ad1525aaa3fbe60d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9
  repeat' (first | ks_step_no_unfold | split)

theorem kseg_sysRegWrite_seg4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg4 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg4
  refine kseg_ite (fun _ => kseg_handler (kse_DACR32_EL2_SysRegWrite_94b89018206732e0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR_EL2_SysRegWrite_c3f5f844df66ccc8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.LORC_EL1_SysRegWrite_266317162c3d113d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCXTNUM_EL1_SysRegWrite_2b6dcbac83d50af9_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR_EL2_SysRegWrite_6c45c215eb6ac9ec_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_ASGI1R_EL1_SysRegWrite_588d10b57224783c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_und_SysRegWrite_684160009ec60b5e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SSBS_SysRegWrite_9913e9eaee3498e8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CPTR_EL3_SysRegWrite_3835d83d048c2034_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.S2POR_EL1_SysRegWrite_9557ee7f2cc1821f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGRTR2_EL2_SysRegWrite_31d517272a11cc63_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TPIDRRO_EL0_SysRegWrite_7203698352c87d5e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTP_CVAL_EL0_SysRegWrite_226b60eb1c89b722_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_RMR_EL3_SysRegWrite_d2303115883d7964 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_HCR_EL2_SysRegWrite_d09a9dfdfbf35716_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_IGRPEN0_EL1_SysRegWrite_dcea5bb07e468846 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHPS_TVAL_EL2_SysRegWrite_f57d636a80644cd9_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_A1_EL2_SysRegWrite_bc98456a1287bbce_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR_EL1_SysRegWrite_88ac7594e16a57fe_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SCXTNUM_EL0_SysRegWrite_9142402a828d0db8 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_TPIDR2_EL0_SysRegWrite_6f661a4b0c2ce1c0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMCR_EL0_SysRegWrite_2f94c2f617db2cff el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_8ab800439a780c49 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_be305c61a9d21074 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_e5c1db8ac0393d51 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_73acab900a26c809 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_08629c5414f88eb2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_9c9ce3a923ecf708 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_27dc77fd10e2aefe el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_b2918213479c6eeb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_824f3bcfe3c44081 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_10b130ab758fd16f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_5ea3d20a15000ec4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_07ced952b9f9c26f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_00cca0c3f5f0c589 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_3653857cd3f8b570 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_4e419851d7f8c37f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVCNTR_EL0_SysRegWrite_2ea680a33713cf5f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HDFGRTR2_EL2_SysRegWrite_43901f5d0ed8f1ff_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGPRCR_EL1_SysRegWrite_61b4445159bc717f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMCNTENCLR_EL0_SysRegWrite_a090684957c3346b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SDER32_EL3_SysRegWrite_b1dc0570bf04f2cb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HPFAR_EL2_SysRegWrite_cc86ce0a0fcde19a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VMPIDR_EL2_SysRegWrite_652dff4d193b16d2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDSELR_EL1_SysRegWrite_96ef452973a846b6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGDTR_EL0_SysRegWrite_a660c15660434176 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICV_EOIR0_EL1_SysRegWrite_4d99677932f49dc7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APIAKeyHi_EL1_SysRegWrite_dd50986e83c65aba_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCXTNUM_EL3_SysRegWrite_5070eac7134cb9ba_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APGAKeyHi_EL1_SysRegWrite_5d36b28ead1bb298_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VBAR_EL3_SysRegWrite_a4ea3bd6f4a6393d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_TPIDR_EL0_SysRegWrite_0cc7097850c46a2a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDCR_EL2_SysRegWrite_b68bb751a2e2a82d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SP_EL1_SysRegWrite_ef3afaab001d7071_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.UAO_SysRegWrite_3265e241e210a049_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIR_EL1_SysRegWrite_1431f0a180293b57_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIR_EL1_SysRegWrite_da3aa8710c2ede05_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTKCTL_EL1_SysRegWrite_b6b89671d5078ba5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIR_EL2_SysRegWrite_7db7df9a9032c95e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APIBKeyLo_EL1_SysRegWrite_7cc3f2a575353b80_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.LORN_EL1_SysRegWrite_8a9df4ed50885fe4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_EL3_SysRegWrite_456470f5b76b34d3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APDBKeyHi_EL1_SysRegWrite_dcaaae97706e7922_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VMECID_P_EL2_SysRegWrite_b0549714107a13fc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SMPRIMAP_EL2_SysRegWrite_910f2a82defe4998_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.OSECCR_EL1_SysRegWrite_e6c17a3df51100b5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGVCR32_EL2_SysRegWrite_2027ba18d0bb0f7c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGRTR_EL2_SysRegWrite_fa73b98f16c9efee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CPTR_EL2_SysRegWrite_26c85eb30bcb8d19_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTV_CVAL_EL0_SysRegWrite_ad2fa653919bf7cc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HCRX_EL2_SysRegWrite_e32bbb7de8dc8ae3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_POR_EL0_SysRegWrite_ebaa371431c9b104 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SP_EL0_SysRegWrite_eb3954d261630177_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMXEVCNTR_EL0_SysRegWrite_d3c59aa061d63534 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGWTR2_EL2_SysRegWrite_9115a08ec76ef20a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMINTENSET_EL1_SysRegWrite_9368dd5ceffac1da_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIRE0_EL2_SysRegWrite_13593dc3e37a5186_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIRE0_EL2_SysRegWrite_8aee2c676081a490_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_P1_EL2_SysRegWrite_3807276157365bf3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_ICC_SGI1R_EL1_SysRegWrite_bd688469b6075cd1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HACR_EL2_SysRegWrite_a6347b2f3c503b39_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMSELR_EL0_SysRegWrite_3811b80bc21b4614 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR2_EL3_SysRegWrite_2519753087e4450a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DIT_SysRegWrite_cb82290c1722296d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCR_EL3_SysRegWrite_b664c319973b52d6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICC_SRE_EL3_SysRegWrite_b650b212ede313fc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR1_EL3_SysRegWrite_9124b1facd539906_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HDFGWTR_EL2_SysRegWrite_5484cb7bd2cd2662_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APGAKeyLo_EL1_SysRegWrite_8f5946d931efbfec_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APDAKeyHi_EL1_SysRegWrite_9127291587c7ea6e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTPS_CVAL_EL1_SysRegWrite_0efe14958ca47dee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTPS_TVAL_EL1_SysRegWrite_fed363b581c49e0d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR2_EL3_SysRegWrite_47b59b09cadb288b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  exact kseg_pure_true

theorem kseg_sysRegWrite_seg5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg5 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg5
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.LOREA_EL1_SysRegWrite_12823f1415052a0d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTV_TVAL_EL0_SysRegWrite_1d3b2670e7bc3a02_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APDBKeyLo_EL1_SysRegWrite_e5f3a17864e0bd24_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGCLAIMCLR_EL1_SysRegWrite_9e17f03f8d2d5748_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_0ffea2b5aaa11a7e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_b07af68aa09a25a4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_b6b7620b2590b0ed el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_d66d369f6bf3258b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_29714f88a060e4b6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_de9cae5804e73d5d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_937d9c663e9c5fac el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_852dfd64d8177f24 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_01d1bc9e52696bd3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_55cdacc69a298806 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_bdc011d5eec3120d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_ff943c25599ed8a6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_5c1b36bf1cfddcd3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_bfd9ab96b75f8397 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_d9115397654925c1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGBVR_EL1_SysRegWrite_fd95b8925256c672 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_f3a1e531b8f544ee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_5c185ce0c31c928c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_e3e0a8c119a9f320_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_91254f0a6285bce0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_c2a564a92621de17_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_7c615d5af77d3ffb_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_0e74b22895679043_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_9a9c86f74847526f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_1e44505a2360dca7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_11bcd12fdb930549_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_fdd8c8e27256c2b3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_23079da74592c125_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_4c12a1266354ed31_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_c31d1fb9ddb2a17a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_b09d023fdf3ab695_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWVR_EL1_SysRegWrite_1fb1fea2e690a0e3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PIRE0_EL1_SysRegWrite_40d0f1452720482a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR0_EL2_SysRegWrite_1b5a40d7cb8265ce_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR2_EL1_SysRegWrite_15a11ef20a82181c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMACCESSR_EL3_SysRegWrite_01596d02a5af2d0d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHV_CTL_EL2_SysRegWrite_33f75e4b41646088_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ZCR_EL3_SysRegWrite_8b6f2f3c0ab9da70_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ZCR_EL1_SysRegWrite_28a1dc91762b9c5d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ZCR_EL1_SysRegWrite_8900d1c129d0830f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ZCR_EL2_SysRegWrite_bd0a9b879ec59921_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SMCR_EL3_SysRegWrite_f161cc4d183ca3de_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SMCR_EL1_SysRegWrite_8e1c739345d9c5c4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SMCR_EL1_SysRegWrite_2f584a7beafe4537_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SMCR_EL2_SysRegWrite_89c07e726ee82646_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM2_EL2_SysRegWrite_8d820331d39fc415 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM6_EL2_SysRegWrite_f9f217fcedaa8488 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM5_EL2_SysRegWrite_6fb2fa1ed08eede5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMHCR_EL2_SysRegWrite_f33f1b3939841d4d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM7_EL2_SysRegWrite_4cef9a0deb73daae el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAM2_EL2_SysRegWrite_50b38ada04e4d75f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAM2_EL2_SysRegWrite_00c9bb10273a16c2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM1_EL2_SysRegWrite_b3375ea335a1385f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM0_EL2_SysRegWrite_207148c31e856fe4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM3_EL2_SysRegWrite_021494dfdc0c0bfb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MPAM3_EL3_SysRegWrite_350da3ad09fd23ed_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAM0_EL1_SysRegWrite_20837bf9c61cd88e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMSM_EL1_SysRegWrite_2a763b1f04834a78 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPM4_EL2_SysRegWrite_b24395e23de9de27 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAM1_EL1_SysRegWrite_6fc49ea36a62b2f9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_MPAMVPMV_EL2_SysRegWrite_b8922db9c7895ed5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TFSR_EL3_SysRegWrite_f3f90e5ae77101da_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TFSRE0_EL1_SysRegWrite_c83d8537b51ba0c0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TFSR_EL2_SysRegWrite_0de052c6a803cdd2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TFSR_EL2_SysRegWrite_e50f9758a2aeae18_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TFSR_EL1_SysRegWrite_ff5023e822575c45_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.RGSR_EL1_SysRegWrite_bd35adfccbaf05b5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCR_EL1_SysRegWrite_f456e3e42b53d94b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_TCO_SysRegWrite_ad1525aaa3fbe60d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  exact kseg_pure_true

end IsaWitness.Std.UserView.Decode
end
