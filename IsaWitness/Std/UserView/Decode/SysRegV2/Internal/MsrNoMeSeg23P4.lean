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

private theorem kse_PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b el op0 op1 CRn op2 CRm t) := by
  unfold PMOVSSET_EL0_SysRegWrite_669267b3fe0a189b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32 el op0 op1 CRn op2 CRm t) := by
  unfold CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd el op0 op1 CRn op2 CRm t) := by
  unfold SPMCNTENCLR_EL0_SysRegWrite_e212b08cd78070bd
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_FPEXC32_EL2_SysRegWrite_5a68dce0d934d834 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (FPEXC32_EL2_SysRegWrite_5a68dce0d934d834 el op0 op1 CRn op2 CRm t) := by
  unfold FPEXC32_EL2_SysRegWrite_5a68dce0d934d834
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3 el op0 op1 CRn op2 CRm t) := by
  unfold PMCCNTR_EL0_SysRegWrite_2c214c15e33f44d3
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_DLR_EL0_SysRegWrite_7614507cf751cf9d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DLR_EL0_SysRegWrite_7614507cf751cf9d el op0 op1 CRn op2 CRm t) := by
  unfold DLR_EL0_SysRegWrite_7614507cf751cf9d
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254 el op0 op1 CRn op2 CRm t) := by
  unfold DBGDTRTX_EL0_SysRegWrite_b44ad1253b524254
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMZR_EL0_SysRegWrite_f0787cf317b2b469 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMZR_EL0_SysRegWrite_f0787cf317b2b469 el op0 op1 CRn op2 CRm t) := by
  unfold PMZR_EL0_SysRegWrite_f0787cf317b2b469
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4 el op0 op1 CRn op2 CRm t) := by
  unfold IFSR32_EL2_SysRegWrite_a0242d47ef5c27a4
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMCR_EL0_SysRegWrite_869f53f4a7621978 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMCR_EL0_SysRegWrite_869f53f4a7621978 el op0 op1 CRn op2 CRm t) := by
  unfold SPMCR_EL0_SysRegWrite_869f53f4a7621978
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b el op0 op1 CRn op2 CRm t) := by
  unfold PMXEVTYPER_EL0_SysRegWrite_1b2a1f5e5253d48b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50 el op0 op1 CRn op2 CRm t) := by
  unfold SPMOVSCLR_EL0_SysRegWrite_631efaee847d8a50
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
