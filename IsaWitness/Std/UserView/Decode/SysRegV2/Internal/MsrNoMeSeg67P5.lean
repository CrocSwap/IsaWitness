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

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52 el op0 op1 CRn op2 CRm t) := by
  unfold S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
