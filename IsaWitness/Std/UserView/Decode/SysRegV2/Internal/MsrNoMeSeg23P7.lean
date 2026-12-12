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

private theorem kse_PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_c66160ca506190dd
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_e54118d0bf5532f2
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_3e371a7e242c16d1
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_ec14374b532998b3
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_9ca8351299928290 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_9ca8351299928290 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_9ca8351299928290
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_cc8c66aa3d716152
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_3665adeaa18329a1
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_30d204a558c459d3
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581 el op0 op1 CRn op2 CRm t) := by
  unfold PMCNTENSET_EL0_SysRegWrite_7f2b4f82117ad581
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
