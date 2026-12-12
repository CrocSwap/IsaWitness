/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMELeaves
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite08
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite09
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite11
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite12

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
