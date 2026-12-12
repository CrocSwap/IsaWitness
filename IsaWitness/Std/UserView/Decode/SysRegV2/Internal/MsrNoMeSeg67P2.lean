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

private theorem kse_AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21 el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99
  repeat' (first | ks_step_no_unfold_v2 | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821
  repeat' (first | ks_step_no_unfold_v2 | split)

end IsaWitness.Std.UserView.Decode.V2
end
