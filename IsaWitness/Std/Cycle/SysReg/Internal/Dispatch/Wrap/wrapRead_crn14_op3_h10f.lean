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
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.W14NumEvt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! AArch64_SysRegRead, encoding case `crn14_op3`, `op1 = 3`, `crm<3:2> = 10`, low field = 11111 (decision 289 phase split; callee summaries per D294). The dispatcher never returns normally here (`hNo`, D345 PMEV family). -/

public theorem wrapRead_crn14_op3_h10f {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hNo : ∀ el : BitVec 2, G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 14) (hv : op0 = 3) (h1 : op1 = 3)
    (hA : (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) = true) (hB : (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2) = false)
    (hL : (Sail.BitVec.castWidth (m := 5) ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0)) != 0b11111#5) = false) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  subst hk hv
  subst h1
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  simp (config := { decide := true }) only [ Int.cast_ofNat_Int, Int.reduceBEq, BitVec.reduceToNat, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine g_runSME ?_
  repeat' (first
    | exact ge_monadLift (g_of_ps (ps_throw (exception.Error_Undefined ()) (by decide)))
    | exact ge_lift (g_of_ps (ps_throw (exception.Error_Undefined ()) (by decide)))
    | exact ge_bind (ge_lift (hNo _)) (fun _ _ h => h.elim) (fun _ h => h.elim)
    | exact ge_bind (ge_monadLift (hNo _)) (fun _ _ h => h.elim) (fun _ h => h.elim)
    | sys_step)
  all_goals (try (intro _ hl; cases hl))

end IsaWitness.Std.Cycle.Proof.SysGen
