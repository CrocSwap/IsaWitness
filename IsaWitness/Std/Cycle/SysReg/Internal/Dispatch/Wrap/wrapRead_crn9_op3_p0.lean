module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p0_cother
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p0_c14
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p0_c10_o7
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p0_c10_oother

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-! D350 split of `wrapRead_crn9_op3` (AArch64_SysRegRead, op0 = 3, CRn = 9): the `op1 = 0` combiners. -/

public theorem wrapRead_crn9_op3_p0_c10 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 9) (hv : op0 = 3) (hw : op1 = 0) (hc : crm = 10) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  by_cases hq : op2 = 7
  · exact wrapRead_crn9_op3_p0_c10_o7 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc hq
  · exact wrapRead_crn9_op3_p0_c10_oother hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc hq

public theorem wrapRead_crn9_op3_p0 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 9) (hv : op0 = 3) (hw : op1 = 0) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  by_cases h10 : crm = 10
  · exact wrapRead_crn9_op3_p0_c10 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw h10
  by_cases h14 : crm = 14
  · exact wrapRead_crn9_op3_p0_c14 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw h14
  exact wrapRead_crn9_op3_p0_cother hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw h10 h14

end IsaWitness.Std.Cycle.Proof.SysGen
