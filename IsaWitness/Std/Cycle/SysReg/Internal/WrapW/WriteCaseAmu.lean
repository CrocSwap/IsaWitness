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

/-!
# DISPRES W3: `AArch64_SysRegWrite`, `op0 = 3`, `crn = 13` (AMU)

One extra pre-dispatch phase (`op1 = 3`: the AMCGCR_EL0 counter-group check, read then possibly UNDEFINED);
otherwise the skeleton of `wrapWrite_other`.
-/

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- An untaken UNDEFINED ends in the weak invariant. -/
private theorem g_undef {W : Footprint} {sX : State} {Pre Is : State → Prop} {α : Type}
    (h : ∀ s, Pre s → ExecW sX s) :
    G Pre Is (ExecW sX) (ExcTakenDone W sX) (sailThrow (exception.Error_Undefined ()) : SailM α) := fun s hs => by
  show RunOK2 _ _ _ ((PreSail.sailThrow _ : SailM α) s)
  simp only [PreSail.sailThrow, EStateM.throw, RunOK2]
  exact ⟨by simp [AllowedExc, IsUNDEFINED, IsSEE, IsUNPREDICTABLE, IsExceptionTaken],
    by simp only [IsExceptionTaken, Bool.false_eq_true, ite_false]; exact h s hs⟩

public theorem wrapWrite_amu {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)) (h13 : crn = 13) :
    GT W sX (AArch64_SysRegWrite 3 op1 crn crm op2 t) := by
  have e4 : (crn == 4) = false := by subst h13; rfl
  have e9 : (crn == 9) = false := by subst h13; rfl
  have e12 : (crn == 12) = false := by subst h13; rfl
  have e13 : (crn == 13) = true := by subst h13; rfl
  have e14 : (crn == 14) = false := by subst h13; rfl
  have eo : (((3 : Int)) == 2) = false := rfl
  have eC : (crn == ((BitVec.toNat (0xC#4) : Nat) : Int)) = false := by subst h13; rfl
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp only [e4, e9, e12, e13, e14, eo, eC, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_xread_pin t ht (fun x hxv => ?_)
  split
  · refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
    · sys_steps
      all_goals first
        | exact ge_monadLift (g_undef (fun _ h => le_execW h))
        | exact ge_lift (g_undef (fun _ h => le_execW h))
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
  · refine ge_bind_same (ge_monadLift (g_of_ps pmuCounterMask_ps)) (fun _ => ?_) (fun _ h => le_execW h)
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
end IsaWitness.Std.Cycle.Proof.SysGen
