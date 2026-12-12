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

public theorem wrapWrite_crn12_rest {W : Footprint} {sX : State} (hWd : W.Pairwise Exception.Disj)
    (op1 crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0)
      (integer_subrange op1 2 0) (integer_subrange 12 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (h0 : ((op1 == 0) && (op2 == 3) && (crm == 8)) = false)
    (h1 : ((op1 == 0) && (op2 == 3) && (crm == 12)) = false)
    (h2 : ((op1 == 0) && (op2 == 4) && (crm == 12)) = false)
    (h3 : ((op1 == 6) && (op2 == 4) && (crm == 12)) = false)
    (h4 : ((op1 == 4) && (op2 == 7) && (crm == 11)) = false)
    (h5 : ((op1 == 0) && (op2 == 6) && (crm == 12)) = false)
    (h6 : ((op1 == 0) && (op2 == 7) && (crm == 12)) = false)
    (hr : (((op1 == 6) || (op1 == 4) || (op1 == 0)) && (op2 == 2) && (crm == 0)) = false) :
    GT W sX (AArch64_SysRegWrite 3 op1 12 crm op2 t) := by
  have e2 : ((3 : Int) == 2) = false := rfl
  have e9 : ((12 : Int) == 9) = false := rfl
  have e13 : ((12 : Int) == 13) = false := rfl
  have e14 : ((12 : Int) == 14) = false := rfl
  have e4 : ((12 : Int) == 4) = false := rfl
  have ec : ((12 : Int) == (BitVec.toNat 0xC#4 : Int)) = true := rfl
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp only [e2, e9, e13, e14, e4, ec, beq_self_eq_true, Bool.true_and, Bool.and_true,
    h0, h1, h2, h3, h4, h5, h6, hr, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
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
end IsaWitness.Std.Cycle.Proof.SysGen
