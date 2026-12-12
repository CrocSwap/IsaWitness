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

private theorem kse_PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_bd30e84b2c72691b
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_99f3a73b00c28141
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_f69d469ebde727ad
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_103d29a45c9a97d5
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_83e6f39262ce431e
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_22af59188966bea5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_22af59188966bea5 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_22af59188966bea5
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_1fbed854e7b6ea60
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_4512e22da5c9c652
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_085f9c623183c27e
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_544bb3207feb251f
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_d6920d44b4c15575
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_PMEVTYPER_EL0_SysRegWrite_73822ad328f88229 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (PMEVTYPER_EL0_SysRegWrite_73822ad328f88229 el op0 op1 CRn op2 CRm t) := by
  unfold PMEVTYPER_EL0_SysRegWrite_73822ad328f88229
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
