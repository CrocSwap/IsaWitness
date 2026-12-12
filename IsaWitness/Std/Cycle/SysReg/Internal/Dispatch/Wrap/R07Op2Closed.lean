/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn7_op2_p3
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn7_op2_pother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn7_op2_p0_oother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn7_op2_p0_o6_c8
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn7_op2_p0_o6_c9
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn7_op2_p0_o6_c14
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn7_op2_p0_o6_cother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn0_op2_p0
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn0_op2_pother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn0_op2_p3_c1
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn0_op2_p3_cother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn0_op2_p3_c4_oother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn0_op2_p3_c5_oother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.DccLeaves

/-! # DISPRES-90 W2 (D338/D341): the read cases `CRn = 7, op0 = 2` and `CRn = 0, op0 = 2`

Each case is the Int case split over the leaf lemmas. The leaves were split by `op1`, `op2` and `CRm` to fit the
per-module CPU budget. `CRn = 0` also takes `TdccOnAt` (D331) for the EL0 debug-comms encodings `(2,3,0,4|5,0)`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- **Read case `CRn = 7, op0 = 2`** (`DBGCLAIM*`, `DBGAUTHSTATUS`, ...). -/
public theorem wrapRead_crn7_op2 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 7) (hv : op0 = 2) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  by_cases h1 : op1 = 0
  · by_cases h2 : op2 = 6
    · by_cases m8 : crm = 8
      · exact wrapRead_crn7_op2_p0_o6_c8 hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 h2 m8
      by_cases m9 : crm = 9
      · exact wrapRead_crn7_op2_p0_o6_c9 hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 h2 m9
      by_cases m14 : crm = 14
      · exact wrapRead_crn7_op2_p0_o6_c14 hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 h2 m14
      exact wrapRead_crn7_op2_p0_o6_cother hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 h2 m8 m9 m14
    · exact wrapRead_crn7_op2_p0_oother hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 h2
  by_cases h3 : op1 = 3
  · exact wrapRead_crn7_op2_p3 hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h3
  exact wrapRead_crn7_op2_pother hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 h3

/-- **Read case `CRn = 0, op0 = 2`** (`MDCCINT`, `MDSCR`, the debug-comms registers, ...), under `TdccOnAt`. -/
public theorem wrapRead_crn0_op2 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (hD : TdccOnAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 0) (hv : op0 = 2) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  by_cases h1 : op1 = 0
  · exact wrapRead_crn0_op2_p0 hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1
  by_cases h3 : op1 = 3
  · by_cases q1 : crm = 1
    · exact wrapRead_crn0_op2_p3_c1 hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h3 q1
    by_cases q4 : crm = 4
    · by_cases z : op2 = 0
      · exact wrapRead_crn0_op2_p3_c4_o0 hFp ha64 hd hT hP hS hD op0 op1 crn crm op2 t ht hAG hk hv h3 q4 z
      · exact wrapRead_crn0_op2_p3_c4_oother hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h3 q4 z
    by_cases q5 : crm = 5
    · by_cases z : op2 = 0
      · exact wrapRead_crn0_op2_p3_c5_o0 hFp ha64 hd hT hP hS hD op0 op1 crn crm op2 t ht hAG hk hv h3 q5 z
      · exact wrapRead_crn0_op2_p3_c5_oother hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h3 q5 z
    exact wrapRead_crn0_op2_p3_cother hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h3 q1 q4 q5
  exact wrapRead_crn0_op2_pother hFp ha64 hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h1 h3

end IsaWitness.Std.Cycle.Proof.SysGen
