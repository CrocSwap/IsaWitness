module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
public import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c12
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c13
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_c14
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3_cother

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-! AArch64_SysRegRead, encoding case `crn9_op3`, sub-case `p3` (D350 split): case split over the leaves. -/

public theorem wrapRead_crn9_op3_p3 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 9) (hv : op0 = 3) (hw : op1 = 3) (hScope : crm = 13 → op2 ≠ 2) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  by_cases hc12 : crm = 12
  · exact wrapRead_crn9_op3_p3_c12 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc12
  by_cases hc13 : crm = 13
  · exact wrapRead_crn9_op3_p3_c13 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc13 (hScope hc13)
  by_cases hc14 : crm = 14
  · exact wrapRead_crn9_op3_p3_c14 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc14
  exact wrapRead_crn9_op3_p3_cother hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv hw hc12 hc13 hc14

end IsaWitness.Std.Cycle.Proof.SysGen
