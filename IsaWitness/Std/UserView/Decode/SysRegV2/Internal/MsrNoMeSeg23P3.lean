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

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_df46bde4a98df889
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_098b2f43a6b02fc6
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_f9120e686bac1284
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_91f23b951f61a56d
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_2378547a2e24476f
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_93c3d2ea6e6e387c
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_5025c58a115fd550
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_7dce83dc121838ba
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_d04d1aa656252a7a
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_4cd57f5297b70cc6
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28 el op0 op1 CRn op2 CRm t) := by
  unfold SPMEVTYPER_EL0_SysRegWrite_46f7fc9c89e9ac28
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SVCR_SysRegWrite_6af153139ced98f4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SVCR_SysRegWrite_6af153139ced98f4 el op0 op1 CRn op2 CRm t) := by
  unfold SVCR_SysRegWrite_6af153139ced98f4
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
