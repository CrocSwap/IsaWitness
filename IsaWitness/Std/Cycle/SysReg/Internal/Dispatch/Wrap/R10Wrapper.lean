/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.W2NvVal
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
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

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
open IsaWitness.Std.Cycle
private theorem currentSecurityState_pw {W : Footprint} {sX : State} : Pw W sX (CurrentSecurityState ()) := by
  intro s hs
  have hr := (cycleExecReady_iff s).1 hs.1
  have h0 : s.regs.PSTATE.EL = 0#2 := hr.1.user.el0
  have hrme : featureAt s.regs .FEAT_RME = false := hr.2.1
  have hrun : CurrentSecurityState () s = SecurityStateAtEL EL0 s := by
    unfold CurrentSecurityState
    rw [Regime.bind_okS (show (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s from rfl), h0]
    rfl
  obtain ⟨v, t, hok, h1, h2, h3⟩ := securityStateAtEL0_same s hrme
  rw [hrun, hok]
  exact execW_same h1 h2 h3 hs
public theorem wrapRead_crn10_op3_closed {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el, GT W sX (AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 10) (hv : op0 = 3) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  subst hk hv
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  simp (config := { decide := true }) only [Int.cast_ofNat_Int, Int.reduceBEq, BitVec.reduceToNat, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine g_runSME ?_
  have hn : t.toNat < 2^5 := by omega
  have he : t = ((BitVec.ofNat 5 t.toNat).toNat : Int) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
  have hX : Ps W sX (X_read t 64) := he.symm ▸ ps_x_read64 W sX (BitVec.ofNat 5 t.toNat)
  have hR : Pw W sX (X_read t 64) := he.symm ▸ pw_x_read64 W sX (BitVec.ofNat 5 t.toNat)
  have hSx : ∀ v : BitVec 64, Pw W sX (X_set t 64 v) := by rw [he]; exact pw_x_set64 W sX _
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same (ge_monadLift (g_of_ps hX)) (fun _ => ?_) (fun _ h => le_execW h)
  refine ge_bind_same (ge_monadLift (g_of_ps (ps_readReg _))) (fun ps => ?_) (fun _ h => le_execW h)
  refine ge_bind_post (ge_monadLift (hAG _)) (fun _ => ?_)
  have hSec : Pw W sX (CurrentSecurityState ()) := currentSecurityState_pw
  have hMP : Pw W sX (MPAM3_EL3_read ()) := by
    unfold MPAM3_EL3_read
    exact pw_bind (pw_readReg _) fun _ => pw_bind (pw_readReg _) fun _ => pw_pure _
  all_goals refine ge_ite _ ?_ ?_
  all_goals try
    refine ge_bind_post ?_ (fun _ => ?_)
    · rw [bind_assoc]
      refine ge_const_bind (m := HaveRME ()) false (fun s h => cHaveRME h) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ge_pure _ (fun _ h => h)
  all_goals refine ge_ite _ ?_ ?_
  all_goals try
    refine ge_bind_post ?_ (fun _ => ?_)
    · rw [bind_assoc]
      refine ge_const_bind (m := HaveRME ()) false (fun s h => cHaveRME h) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ge_pure _ (fun _ h => h)
  all_goals refine ge_ite _ ?_ ?_
  all_goals first
  | refine ge_bind_post (ge_monadLift (g_of_pw hSec)) (fun _ => ?_)
    refine ge_ite _ ?_ (ge_pure _ (fun _ h => h))
    refine ge_bind_post (ge_monadLift (g_of_pw hR)) (fun _ => ?_)
    refine ge_bind_post (ge_monadLift (g_of_pw hMP)) (fun _ => ?_)
    exact ge_monadLift (g_of_pw (hSx _))
  | refine ge_bind_post (ge_monadLift (okW.ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL hFp ha64 _ _ _ _ _)) (fun _ => ?_)
    repeat' (first
      | exact ge_monadLift (g_of_pw hR)
      | exact ge_monadLift (g_of_pw (hSx _))
      | exact ge_pure _ (fun _ h => h)
      | refine ge_bind_post ?_ (fun _ => ?_)
      | refine ge_ite _ ?_ ?_)

end IsaWitness.Std.Cycle.Proof.SysGen
