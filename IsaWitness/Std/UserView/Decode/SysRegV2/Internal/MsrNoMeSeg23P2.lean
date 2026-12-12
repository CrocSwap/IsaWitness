/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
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

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem kse_PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_d19f1d744e0cb4cf
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_28428b7f8542a82a
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_1ce549036f40439b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc el op0 op1 CRn op2 CRm t) := by
  unfold CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98 el op0 op1 CRn op2 CRm t) := by
  unfold SPMOVSSET_EL0_SysRegWrite_2a7560d8e9955a98
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b el op0 op1 CRn op2 CRm t) := by
  unfold CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_NZCV_SysRegWrite_a24ec14709a57410 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (NZCV_SysRegWrite_a24ec14709a57410 el op0 op1 CRn op2 CRm t) := by
  unfold NZCV_SysRegWrite_a24ec14709a57410
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_f79086ccec170944
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_ccaf15f0e189ded0
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_99f1a4973d26a8c2
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_4393696836cb717a
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_dbe2b870ee80c8aa
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
