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

private theorem kse_PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el op0 op1 CRn op2 CRm t) := by
  unfold PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_29f48446776d7ca1
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4a98a0a209c3826c
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_f759ab24c365c88f
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_cac95f0b279e6d98
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_983325f763a0f9db
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_23d83a8d84cf4328
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4f241cdbcd0057d7
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_de0f20dc7b83e1f6
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_c1033a183cde77b2
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_bee5b17c9678351b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_91074e3d22d815e7
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
