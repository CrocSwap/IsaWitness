module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
public import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c12_q0
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c12_q1
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c12_q2
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c12_q3
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c12_qother

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-! AArch64_SysRegRead, encoding case `crn9_op3`, sub-case `p3_c12` (D350 split): case split over the leaves. -/

public theorem wrapRead_crn9_op3_p3_c12 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 9) (hv : op0 = 3) (hw : op1 = 3) (hc : crm = 12) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  by_cases hq0 : op2 = 0
  · exact wrapRead_crn9_op3_p3_c12_q0 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc hq0
  by_cases hq1 : op2 = 1
  · exact wrapRead_crn9_op3_p3_c12_q1 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc hq1
  by_cases hq2 : op2 = 2
  · exact wrapRead_crn9_op3_p3_c12_q2 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc hq2
  by_cases hq3 : op2 = 3
  · exact wrapRead_crn9_op3_p3_c12_q3 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc hq3
  exact wrapRead_crn9_op3_p3_c12_qother hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc hq0 hq1 hq2 hq3

end IsaWitness.Std.Cycle.Proof.SysGen
