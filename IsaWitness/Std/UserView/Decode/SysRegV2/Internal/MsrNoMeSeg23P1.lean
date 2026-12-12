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

private theorem kse_PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_f3ccdb6f88982dfd
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_97e51861c983d469 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_97e51861c983d469 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_97e51861c983d469
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_6fa8164f702c143b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_46fa59434268506b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_46fa59434268506b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_46fa59434268506b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_934ceed712a1fe87
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_3e724035ba50ef26
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_603c37a04504b19f
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_9232da1ea5d3e3e4
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_a6565ec15f45df72
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_a6cb14c3d935c495
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_5857ee61524b9c75
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVCNTR_EL0_SysRegWrite_006921f0b11f4908
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
