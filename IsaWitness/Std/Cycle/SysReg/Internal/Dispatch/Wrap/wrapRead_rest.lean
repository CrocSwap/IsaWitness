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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! AArch64_SysRegRead, encoding case `rest` (decision 289 phase split; callee summaries per D294). -/

public theorem wrapRead_rest {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (c0 : crn ≠ 0)
    (c1 : crn ≠ 1)
    (c2 : crn ≠ 2)
    (c4 : crn ≠ 4)
    (c5 : crn ≠ 5)
    (c7 : crn ≠ 7)
    (c8 : crn ≠ 8)
    (c9 : crn ≠ 9)
    (c10 : crn ≠ 10)
    (c12 : crn ≠ 12)
    (c13 : crn ≠ 13)
    (c14 : crn ≠ 14) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  have e0 : (crn == 0) = false := by simpa using c0
  have e1 : (crn == 1) = false := by simpa using c1
  have e2 : (crn == 2) = false := by simpa using c2
  have e4 : (crn == 4) = false := by simpa using c4
  have e5 : (crn == 5) = false := by simpa using c5
  have e7 : (crn == 7) = false := by simpa using c7
  have e8 : (crn == 8) = false := by simpa using c8
  have e9 : (crn == 9) = false := by simpa using c9
  have e10 : (crn == 10) = false := by simpa using c10
  have e12 : (crn == 12) = false := by simpa using c12
  have e13 : (crn == 13) = false := by simpa using c13
  have e14 : (crn == 14) = false := by simpa using c14
  have e10c : (crn == ((10 : Nat) : Int)) = false := by simpa using c10
  have e12c : (crn == ((12 : Nat) : Int)) = false := by simpa using c12
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  simp (config := { decide := true }) only [e10c, e12c, e0, e1, e2, e4, e5, e7, e8, e9, e10, e12, e13, e14, Int.reduceBEq, BitVec.reduceToNat, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine g_runSME ?_
  repeat' (first
    | (refine ge_bind_post (ge_lift ?_) (fun _ => ?_); first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | (refine ge_lift ?_; first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | (sys_fits (ge_bind_post (ge_monadLift (hAG _ _ _ _ _ _ _ ht)) (fun _ => ?_)); refine ge_bind_post (ge_monadLift (hAG _ _ _ _ _ _ _ ht)) (fun _ => ?_))
    | refine ge_false_bind_liftM ?_ (checkNV_val e4) ?_
    | refine ge_false_bind ?_ (checkNV_val e4) ?_
    | refine ge_false_bind_lift ?_ (checkNV_val e4) ?_
    | (ev_head ArmFull.Functions.AArch64_AutoGen_SysRegRead; first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | (sys_bind_t; refine g_bind_post ?_ (fun _ => ?_); first | exact hAG _ | (simp only [integer_subrange] at hAG ⊢; exact hAG _))
    | sys_step)
  all_goals (try (intro _ hl; cases hl))

end IsaWitness.Std.Cycle.Proof.SysGen
