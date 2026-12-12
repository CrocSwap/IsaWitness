module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Callees.RdAll
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Callees.RdAll
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadKit
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.W2NvVal
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R9Mask

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! AArch64_SysRegRead, encoding case `crn9_op3`, sub-case `p3_c12_qother` (D350 split) (decision 289 phase split; callee summaries per D294). -/

public theorem wrapRead_crn9_op3_p3_c12_qother {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 9) (hv : op0 = 3) (hw : op1 = 3) (hc : crm = 12) (hq0 : op2 ≠ 0) (hq1 : op2 ≠ 1) (hq2 : op2 ≠ 2) (hq3 : op2 ≠ 3) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  subst hk hv
  subst hw
  subst hc
  have e_op20 : (op2 == 0) = false := by simpa using hq0
  have e_op21 : (op2 == 1) = false := by simpa using hq1
  have e_op22 : (op2 == 2) = false := by simpa using hq2
  have e_op23 : (op2 == 3) = false := by simpa using hq3
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  simp (config := { decide := true }) only [e_op20, e_op21, e_op22, e_op23, Int.cast_ofNat_Int, Int.reduceBEq, BitVec.reduceToNat, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine g_runSME ?_
  repeat' (first
    | (refine ge_bind_post (ge_lift ?_) (fun _ => ?_); first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | (refine ge_lift ?_; first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | (ev_head ArmFull.Functions.AArch64_AutoGen_SysRegRead; first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | (sys_bind_t; refine g_bind_post ?_ (fun _ => ?_); first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | sys_step)
  all_goals (try (intro _ hl; first | exact IsaWitness.Std.Cycle.Proof.pmuCounterMask_pw _ hl | exact IsaWitness.Std.Cycle.Proof.accessible_pw _ hl | cases hl))

end IsaWitness.Std.Cycle.Proof.SysGen
