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
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.W9Pre
import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmxevStop

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! AArch64_SysRegRead, encoding case `crn9_op3`, sub-case `p3_c13_q1` (D350 split) (decision 289 phase split; callee summaries per D294). -/

public theorem wrapRead_crn9_op3_p3_c13_q1 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 9) (hv : op0 = 3) (hw : op1 = 3) (hc : crm = 13) (hq : op2 = 1) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  subst hk hv
  subst hw
  subst hc hq
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  have hpre := ge_pmxev_pre hFp ha64 1
  simp (config := { decide := true }) only [Int.cast_ofNat_Int, BitVec.reduceToNat, pure_bind, ↓reduceIte] at hpre ⊢
  refine g_runSME ?_
  refine ge_bind_same ?_ (fun _ => ?_) ?_
  · repeat' sys_step
  refine ge_bind_same ?_ (fun _ => ?_) ?_
  · repeat' sys_step
  refine ge_bind_same ?_ (fun _ => ?_) ?_
  · repeat' sys_step
  apply ge_ite
  refine ge_bind_same hpre (fun _ => ?_) ?_
  repeat' (first
    | exact ge_bind (ge_lift (pmxevTypeNoOk hFp ha64 hP t _)) (fun _ _ h => h.elim) (fun _ h => h.elim)
    | exact ge_bind (ge_monadLift (pmxevTypeNoOk hFp ha64 hP t _)) (fun _ _ h => h.elim) (fun _ h => h.elim)
    | sys_step)
  all_goals (try (intro _ hl; cases hl))

end IsaWitness.Std.Cycle.Proof.SysGen
