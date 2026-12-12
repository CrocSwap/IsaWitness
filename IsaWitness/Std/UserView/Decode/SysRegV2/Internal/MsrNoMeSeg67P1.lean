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

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMCR_EL0_SysRegWrite_6a9019dd97aa8af1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCR_EL0_SysRegWrite_6a9019dd97aa8af1 el op0 op1 CRn op2 CRm t) := by
  unfold AMCR_EL0_SysRegWrite_6a9019dd97aa8af1
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
