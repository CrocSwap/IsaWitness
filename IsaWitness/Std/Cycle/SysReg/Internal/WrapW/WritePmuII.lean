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
# DISPRES D335: `AArch64_SysRegWrite`, PMU case (ii): `op0 = 3, op1 = 3, crn = 9, crm = 13, op2 ∉ {1, 2}`

The pre-dispatch `PMXEVTYPER`/`PMXEVCNTR` check (`w__57`) needs `op2 ∈ {1, 2}`, so it returns `false` and does
nothing. Every other wrapper phase needs `crn ≠ 9`, `crm ∈ {12, 14}` or `op1 = 0`, so the wrapper is the plain skeleton
of `wrapWrite_op3_rest` around the dispatch (`PMCCNTR_EL0` at `op2 = 0`).
-/

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public theorem wrapWrite_pmu_ii {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0)
      (integer_subrange 3 2 0) (integer_subrange 9 3 0) (integer_subrange op2 2 0) (integer_subrange 13 3 0) t))
    (h1 : op2 ≠ 1) (h2 : op2 ≠ 2) :
    GT W sX (AArch64_SysRegWrite 3 3 9 13 op2 t) := by
  have e1 : (op2 == 1) = false := by simpa using h1
  have e2 : (op2 == 2) = false := by simpa using h2
  have l1 : (((3 : Int)) == 2) = false := by decide
  have l2 : (((3 : Int)) == 0) = false := by decide
  have l3 : (((3 : Int)) == 1) = false := by decide
  have l4 : (((3 : Int)) == 4) = false := by decide
  have l5 : (((3 : Int)) == 6) = false := by decide
  have l6 : (((9 : Int)) == 0) = false := by decide
  have l7 : (((9 : Int)) == 1) = false := by decide
  have l8 : (((9 : Int)) == 4) = false := by decide
  have l9 : (((9 : Int)) == 7) = false := by decide
  have l10 : (((9 : Int)) == 12) = false := by decide
  have l11 : (((9 : Int)) == 13) = false := by decide
  have l12 : (((9 : Int)) == 14) = false := by decide
  have l13 : (((13 : Int)) == 0) = false := by decide
  have l14 : (((13 : Int)) == 4) = false := by decide
  have l15 : (((13 : Int)) == 5) = false := by decide
  have l16 : (((13 : Int)) == 6) = false := by decide
  have l17 : (((13 : Int)) == 8) = false := by decide
  have l18 : (((13 : Int)) == 9) = false := by decide
  have l19 : (((13 : Int)) == 11) = false := by decide
  have l20 : (((13 : Int)) == 12) = false := by decide
  have l21 : (((13 : Int)) == 14) = false := by decide
  have lC : (((9 : Int)) == ((BitVec.toNat (0xC#4) : Nat) : Int)) = false := by decide
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp only [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, lC, e1, e2, beq_self_eq_true, Bool.true_and, Bool.and_true,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure_bind]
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
