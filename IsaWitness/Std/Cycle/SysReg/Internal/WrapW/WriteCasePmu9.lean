/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteXPin
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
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
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import Lean

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

/-! DISPRES D328 (ct-1): the PMU group default case, op0 = op1 = 3, CRn 9, every wrapper guard false.
Original template:
# DISPRES W3: `AArch64_SysRegWrite`, `op0 = 3`, `crn ∉ {4, 9, 12, 13, 14}`

No wrapper phase applies; skeleton as `wrapWrite_other`.
-/

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public theorem wrapWrite_op3_crn9_default {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 3 2 0)
      (integer_subrange 9 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hA : ((op2 == 3) && ((crm == 12) || (crm == 14))) = false)
    (hB : (((op2 == 1) || (op2 == 2)) && (crm == 12)) = false)
    (hC : ((op2 == 0) && (crm == 12)) = false)
    (hD : (crm == 13) = false)
    (hE : ((op2 == 4) && (crm == 12)) = false) :
    GT W sX (AArch64_SysRegWrite 3 3 9 crm op2 t) := by
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp only [hA, hB, hC, hD, hE, Int.reduceBEq, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_xread_pin t ht (fun x hxv => ?_)
  refine ge_bind_same (ge_monadLift (g_of_ps pmuCounterMask_ps)) (fun _ => ?_) (fun _ h => le_execW h)
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_xread_pin t ht (fun y hyv => ?_)
  refine ge_bind_same ?_ (fun q => ?_) (fun _ h => le_execW h)
  · split
    · have hn : ¬ GprFixed W t := by
        intro hf
        simp [hxv hf, hyv hf] at *
      refine ge_xread_pin t ht (fun v _ => ?_)
      refine ge_bind_same (ge_monadLift (g_of_ps (ps_xset_mem hWd t ht _ hn))) (fun _ => ?_) (fun _ h => h)
      exact ge_pure _ (fun _ h => h)
    · exact ge_pure _ (fun _ h => h)
  refine ge_bind_same (ge_monadLift (g_of_ps (ps_readReg _))) (fun ps => ?_) (fun _ h => le_execW h)
  refine ge_bind_post (ge_monadLift (hAG _)) (fun _ => ?_)
  split
  · have hv : ∀ v : BitVec 64, Pw W sX (X_set t 64 v) := by
      have hn : t.toNat < 2^5 := by omega
      have he : t = ((BitVec.ofNat 5 t.toNat).toNat : Int) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
      rw [he]
      exact pw_x_set64 W sX _
    exact ge_bind_post (ge_monadLift (g_of_pw (hv _))) (fun _ => ge_pure _ (fun _ h => h))
  · exact ge_pure _ (fun _ h => h)

/-- Non-vacuity: the case hypotheses hold at `CRm = 0`, `op2 = 0` (an encoding of the default case). -/
public theorem wrapWrite_op3_crn9_default_hyps_sat :
    (((0 : Int) == 3) && (((0 : Int) == 12) || ((0 : Int) == 14))) = false ∧
    ((((0 : Int) == 1) || ((0 : Int) == 2)) && ((0 : Int) == 12)) = false ∧
    (((0 : Int) == 0) && ((0 : Int) == 12)) = false ∧ ((0 : Int) == 13) = false ∧
    (((0 : Int) == 4) && ((0 : Int) == 12)) = false := by decide

end IsaWitness.Std.Cycle.Proof.SysGen
