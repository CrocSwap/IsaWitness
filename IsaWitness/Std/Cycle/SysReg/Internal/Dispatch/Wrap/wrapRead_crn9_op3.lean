module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p0
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_p3
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op3_pother

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-! AArch64_SysRegRead, encoding case `crn9_op3` (decision 289 phase split; callee summaries per D294), assembled
from the D350 split by `op1` (`p0` ct-1, `p3` modsys, `pother`).
D357 excludes the PMXEVCNTR_EL0 read because the Sail post-check can fail at SEL = 31. -/

public theorem wrapRead_crn9_op3 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 9) (hv : op0 = 3)
    (hScope : op1 = 3 → crm = 13 → op2 ≠ 2) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  by_cases h0 : op1 = 0
  · exact wrapRead_crn9_op3_p0 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h0
  by_cases h3 : op1 = 3
  · exact wrapRead_crn9_op3_p3 hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h3 (hScope h3)
  exact wrapRead_crn9_op3_pother hFp ha64 _hd hT hP hS op0 op1 crn crm op2 t ht hAG hk hv h0 h3

end IsaWitness.Std.Cycle.Proof.SysGen
