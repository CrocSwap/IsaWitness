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

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

set_option hygiene false in
local macro "dbg_unchanged" : tactic => `(tactic| (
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
))
public theorem wrapWrite_dbg_pass {W : Footprint} {sX : State}
    (hWd : W.Pairwise Exception.Disj)
    (op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange 2 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hx : ((crn == 0) && (op1 == 0) && (op2 == 5)) = false)
    (hy : ((op1 == 0) && (crn == 7) && (op2 == 6)) = true → (crm == 8) = false ∧ (crm == 9) = false)
    (ho : ((crm == 0) && (crn == 1) && (op1 == 0) && (op2 == 4)) = false)
    (hr : ((op1 == 1) && (crn == 7) && (op2 == 6)) = true → (crm == 8) = false ∧ (crm == 9) = false)
    (hc : ((crn == 0) && (op1 == 3) && (op2 == 0)) = true → (crm == 4) = false ∧ (crm == 5) = false) :
    GT W sX (AArch64_SysRegWrite 2 op1 crn crm op2 t) := by
  have e3 : ((2 : Int) == 3) = false := rfl
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp only [e3, beq_self_eq_true, Bool.true_and, Bool.and_true, hx, ho,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  cases cy : ((op1 == 0) && (crn == 7) && (op2 == 6))
  · cases ct : ((op1 == 1) && (crn == 7) && (op2 == 6))
    · cases cd : ((crn == 0) && (op1 == 3) && (op2 == 0))
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
        dbg_unchanged
      · obtain ⟨h4,h5⟩ := hc cd
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, h4, h5, Bool.and_false]
        dbg_unchanged
    · obtain ⟨h8,h9⟩ := hr ct
      have cd : ((crn == 0) && (op1 == 3) && (op2 == 0)) = false := by
        simp at ct; simp [ct.1.1]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, h8, h9, cd]
      dbg_unchanged
  · obtain ⟨h8,h9⟩ := hy cy
    have cd : ((crn == 0) && (op1 == 3) && (op2 == 0)) = false := by
      simp at cy; simp [cy.1.1]
    have ct : ((op1 == 1) && (crn == 7) && (op2 == 6)) = false := by
      simp at cy; simp [cy.1.1]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, h8, h9, cd, ct, Bool.and_false]
    dbg_unchanged
end IsaWitness.Std.Cycle.Proof.SysGen
