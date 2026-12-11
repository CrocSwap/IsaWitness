/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite04
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite05
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite06
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite07
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite08
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite09
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite11

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem kse_PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_97e51861c983d469 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_97e51861c983d469 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_97e51861c983d469
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_46fa59434268506b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_46fa59434268506b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_46fa59434268506b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc el op0 op1 CRn op2 CRm t) := by
  unfold CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98 el op0 op1 CRn op2 CRm t) := by
  unfold SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b el op0 op1 CRn op2 CRm t) := by
  unfold CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_NZCV_SysRegWrite_a24ec14709a57410 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (NZCV_SysRegWrite_a24ec14709a57410 el op0 op1 CRn op2 CRm t) := by
  unfold NZCV_SysRegWrite_a24ec14709a57410
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SVCR_SysRegWrite_6af153139ced98f4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SVCR_SysRegWrite_6af153139ced98f4 el op0 op1 CRn op2 CRm t) := by
  unfold SVCR_SysRegWrite_6af153139ced98f4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b el op0 op1 CRn op2 CRm t) := by
  unfold PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32 el op0 op1 CRn op2 CRm t) := by
  unfold CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd el op0 op1 CRn op2 CRm t) := by
  unfold SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_FPEXC32_EL2_SysRegWrite_5a68dce0d934d834 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (FPEXC32_EL2_SysRegWrite_5a68dce0d934d834 el op0 op1 CRn op2 CRm t) := by
  unfold FPEXC32_EL2_SysRegWrite_5a68dce0d934d834
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3 el op0 op1 CRn op2 CRm t) := by
  unfold PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DLR_EL0_SysRegWrite_7614507cf751cf9d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DLR_EL0_SysRegWrite_7614507cf751cf9d el op0 op1 CRn op2 CRm t) := by
  unfold DLR_EL0_SysRegWrite_7614507cf751cf9d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 el op0 op1 CRn op2 CRm t) := by
  unfold DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMZR_EL0_SysRegWrite_f0787cf317b2b469 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMZR_EL0_SysRegWrite_f0787cf317b2b469 el op0 op1 CRn op2 CRm t) := by
  unfold PMZR_EL0_SysRegWrite_f0787cf317b2b469
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4 el op0 op1 CRn op2 CRm t) := by
  unfold IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMCR_EL0_SysRegWrite_869f53f4a7621978 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCR_EL0_SysRegWrite_869f53f4a7621978 el op0 op1 CRn op2 CRm t) := by
  unfold SPMCR_EL0_SysRegWrite_869f53f4a7621978
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b el op0 op1 CRn op2 CRm t) := by
  unfold PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50 el op0 op1 CRn op2 CRm t) := by
  unfold SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el op0 op1 CRn op2 CRm t) := by
  unfold PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_22af59188966bea5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_22af59188966bea5 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_22af59188966bea5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_73822ad328f88229 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_73822ad328f88229 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_73822ad328f88229
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_9ca8351299928290 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_9ca8351299928290 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_9ca8351299928290
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581 el op0 op1 CRn op2 CRm t) := by
  unfold PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581
  repeat' (first | ks_step_no_unfold | split)

theorem kseg_sysRegWrite_seg2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg2 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg2
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_97e51861c983d469 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_46fa59434268506b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGITR2_EL2_SysRegWrite_41576daf42281ba5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHV_TVAL_EL2_SysRegWrite_6e74ff633c511335_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_irq_SysRegWrite_ce481d2491908c8e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHP_CVAL_EL2_SysRegWrite_52ce6fca4007d2da_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CSSELR_EL1_SysRegWrite_cd9c3d82f382498a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PFAR_EL2_SysRegWrite_eb19d14238ffe508_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MFAR_EL3_SysRegWrite_036c1c3c4a295873_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_EL2_SysRegWrite_5e3ca78864ff5189_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_EL2_SysRegWrite_abd009a999e4a431_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR_EL1_SysRegWrite_97ed30db0464410e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR_EL1_SysRegWrite_57810e368d8276c0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR2_EL1_SysRegWrite_83a6f9f68c57ef4e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR2_EL1_SysRegWrite_42dbeb1a93efc9fe_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.APDAKeyLo_EL1_SysRegWrite_0e1165080dd4ea81_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_NZCV_SysRegWrite_a24ec14709a57410 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR1_EL1_SysRegWrite_57c6bddf9a2482df_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR1_EL1_SysRegWrite_358d58edce00a180_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMINTENSET_EL1_SysRegWrite_fa02a19125e05aaa_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HFGWTR_EL2_SysRegWrite_f913499e5a0813f2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SMPRI_EL1_SysRegWrite_e2f1d7169c8f876e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMUSERENR_EL0_SysRegWrite_f23002160e944ca2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SVCR_SysRegWrite_6af153139ced98f4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR2_EL2_SysRegWrite_5e16f7d77f725c0b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR2_EL2_SysRegWrite_1e7d4e25c1dcc572_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR2_EL2_SysRegWrite_d6e02923e8c9c534_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHVS_CVAL_EL2_SysRegWrite_5acd4d20ee782a13_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR_EL3_SysRegWrite_5a24dde2d7f68746_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VBAR_EL1_SysRegWrite_2545adf6b767cca1_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR0_EL3_SysRegWrite_1c6f9ccfd5716ce3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR1_EL2_SysRegWrite_a63eac436b30cded_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ELR_EL1_SysRegWrite_68df116f8fbbefed_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_A0_EL2_SysRegWrite_c9ecd55f732bd0ad_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CPACR_EL1_SysRegWrite_c63495641b6492df_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CPACR_EL1_SysRegWrite_8a190aadf7d2b08b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.POR_EL1_SysRegWrite_6a2fde2a51f9c6fc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_EL1_SysRegWrite_f71c6fe811b4fd71_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_FPEXC32_EL2_SysRegWrite_5a68dce0d934d834 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR2_EL2_SysRegWrite_e772542d41ef21f4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR2_EL2_SysRegWrite_947c3848493bf9b8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDSCR_EL1_SysRegWrite_77b35d79c41eeb78_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR_EL3_SysRegWrite_77100e09b4275a77_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSel_SysRegWrite_0f30d004facde41d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPSR_fiq_SysRegWrite_2563b670f1657883_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MECID_P0_EL2_SysRegWrite_e612f6294b4993e5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GPCCR_EL3_SysRegWrite_34a621e690dc851f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DLR_EL0_SysRegWrite_7614507cf751cf9d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.HDFGWTR2_EL2_SysRegWrite_e3193a6400b6a613_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TCR2_EL1_SysRegWrite_8d0ce9228b7cb5c8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTPOFF_EL2_SysRegWrite_daa2a43614202ee5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR0_EL1_SysRegWrite_bfb8a5c21b8a15cd_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AFSR0_EL1_SysRegWrite_be844a45265221f7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VSTTBR_EL2_SysRegWrite_313d4b469c28863c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TRFCR_EL2_SysRegWrite_20a366481946c8fe_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TRFCR_EL2_SysRegWrite_75efd6fa24ddc2b7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHP_CTL_EL2_SysRegWrite_52dddcddc87d9536_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  exact kseg_pure_true

theorem kseg_sysRegWrite_seg3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg3 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg3
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHVS_TVAL_EL2_SysRegWrite_e71ca762af073cad_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHP_TVAL_EL2_SysRegWrite_7488d8357bdbd8b8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMACCESSR_EL2_SysRegWrite_5752c6190c2458e4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMZR_EL0_SysRegWrite_f0787cf317b2b469 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHCTL_EL2_SysRegWrite_ee82b0f294f84a10_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHCTL_EL2_SysRegWrite_c57f8627acf05dc2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.OSDTRRX_EL1_SysRegWrite_8dcacb00f53cccfe_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PFAR_EL1_SysRegWrite_c90f2cb9855a6dbf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PFAR_EL1_SysRegWrite_8a0314eb99395480_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.FAR_EL2_SysRegWrite_81edbabe253f2359_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.FAR_EL2_SysRegWrite_238df3b108707325_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMCR_EL0_SysRegWrite_869f53f4a7621978 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SPMINTENCLR_EL1_SysRegWrite_26843e073959385e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICC_IGRPEN1_EL3_SysRegWrite_b957139b0969fa79_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.S2PIR_EL2_SysRegWrite_137a77ca21811a8a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MAIR2_EL1_SysRegWrite_e1a1cf3df97e5908_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.LORSA_EL1_SysRegWrite_8563a4250c047bc4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_0d601db72f451078_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_3550aa3a97d9acb5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_b844eaa7818871c4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_3fb61300ed3d0b2e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_99531412fe248a70_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_8596ad7b1510b4d0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_26c799c330f26506_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_bbc38f4d76601b93_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_18462f760618e8fe_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_9a01e4eef27687e1_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_2c96fce13ad4bca3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_6b9bd001fa5472bf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_3d5a9e41f298edee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_5874322f7df6e594_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_f25a750222e0315f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.DBGWCR_EL1_SysRegWrite_1c79cf637de59bc4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCXTNUM_EL2_SysRegWrite_79fa24deaac0a4f5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCXTNUM_EL2_SysRegWrite_a7e8bf366cb42aa8_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ESR_EL3_SysRegWrite_d8e4dd481971160d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_22af59188966bea5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_73822ad328f88229 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_9ca8351299928290 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTV_CTL_EL0_SysRegWrite_18ae5268f90eea09_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMIAR_EL1_SysRegWrite_38536ba4d2786fc7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TPIDR_EL3_SysRegWrite_ea00df52cbaac80c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.TRFCR_EL1_SysRegWrite_cc3bca184cf88f2f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.OSDTRTX_EL1_SysRegWrite_a6594f8c79e7c726_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ELR_EL3_SysRegWrite_95989f8c3fc9cabc_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICH_VMCR_EL2_SysRegWrite_dff88313df61ad5f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VPIDR_EL2_SysRegWrite_8d6e5569c8c164cb_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ACTLR_EL3_SysRegWrite_32865ae0e6068940_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICC_CTLR_EL3_SysRegWrite_032d9412ecb7b900_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR_EL2_SysRegWrite_3de2374320961a12_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR_EL2_SysRegWrite_4119e8051bae499e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR_EL2_SysRegWrite_3448b91e0a445f88_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTHPS_CVAL_EL2_SysRegWrite_b8b5a6dbe1e48dd1_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.FAR_EL1_SysRegWrite_6ebf0555a014e9a6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.MDCR_EL3_SysRegWrite_83616ee112453f2c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMAIR_EL3_SysRegWrite_31ae559cd6a97a1f_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.SCTLR2_EL3_SysRegWrite_78fc138b1a53fb7d_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ICC_SRE_EL2_SysRegWrite_84bc0d6cdc7c9072_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.CNTPS_CTL_EL1_SysRegWrite_22bfd6d865a619e7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  exact kseg_pure_true

end IsaWitness.Std.UserView.Decode
end
