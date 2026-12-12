/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
public import IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteGicCrn4
import all IsaWitness.Std.Cycle.SysReg.Internal.WrapW.WriteXPin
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

/-! DISPRES D328/D334 (l6-2): `AArch64_SysRegWrite` at the `ICC_PMR_EL1` encoding `(3, 0, 4, 6, 0)`. The write
dispatcher's first segment calls `ICC_PMR_EL1`'s handler, which never returns normally at EL0 (UNDEFINED or a system
access trap), so the post-dispatch `ICC_PMR_EL1` block (M1549:688) is never reached; then the whole `crn = 4` group. -/

private theorem g_throwUndef_any' {W : Footprint} {sX : State} {α : Type} {Is : State → Prop} :
    G (ExecInvW W sX) Is (ExecW sX) (ExcTakenDone W sX) (sailThrow (exception.Error_Undefined ()) : SailM α) :=
  fun s hs => (ps_throw (W := W) (sX := sX) (α := α) (exception.Error_Undefined ()) (by decide)) s hs

theorem noOk_ICC_PMR_EL1 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (ArmFull.Functions.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e el op0 op1 CRn op2 CRm t) := by
  unfold ArmFull.Functions.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e
  refine g_readPSTATE_bind (fun _ hs => el0_of_execInvW hs) (fun v hv => ?_)
  simp only [hv, EL0, beq_self_eq_true, ↓reduceIte]
  sys_steps
  all_goals first | exact g_throwUndef_any' | (intro l hl; cases hl)

private theorem g_seg_hit_noOk' {Pre Iw E : State → Prop} {β : Type} {H : SailM Unit} {k : Bool → SailM β}
    (hH : G Pre (fun _ => False) Iw E H) :
    G Pre (fun _ => False) Iw E ((H >>= fun _ => (pure false : SailM Bool)) >>= k) :=
  g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) hH (fun _ _ h => h.elim)) (fun _ _ h => h.elim)

theorem seg0_pmr (el : BitVec 2) (t : Int) : AArch64_AutoGen_SysRegWrite__seg0 el 3#2 0#3 4#4 0#3 6#4 t =
    (do ArmFull.Functions.ICC_PMR_EL1_SysRegWrite_4d3a3fb3d6e1e44e el 3#2 0#3 4#4 0#3 6#4 t; pure false) := by
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite__seg0, ↓reduceIte]

/-- At the `ICC_PMR_EL1` encoding the write dispatcher never returns normally from a strong state. -/
theorem noOk_autoGenWrite_pmr {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegWrite el 3#2 0#3 4#4 0#3 6#4 t) := by
  unfold AArch64_AutoGen_SysRegWrite
  rw [seg0_pmr]
  exact g_seg_hit_noOk' (noOk_ICC_PMR_EL1 hFp ha64 hWd hT el _ _ _ _ _ t)

public theorem wrapWrite_crn4_pmr {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (t : Int) (ht : 0 ≤ t ∧ t ≤ 31) :
    GT W sX (AArch64_SysRegWrite 3 0 4 6 0 t) := by
  unfold AArch64_SysRegWrite
  refine g_runSME ?_
  simp (config := {decide := true}) only [beq_self_eq_true, Bool.true_and, Bool.and_true,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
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
  have e0 : integer_subrange (3 : Int) 1 0 = 3#2 := rfl
  have e1 : integer_subrange (0 : Int) 2 0 = 0#3 := rfl
  have e2 : integer_subrange (4 : Int) 3 0 = 4#4 := rfl
  have e4 : integer_subrange (6 : Int) 3 0 = 6#4 := rfl
  simp only [e0, e1, e2, e4]
  exact ge_bind (ge_monadLift (noOk_autoGenWrite_pmr hFp ha64 hWd hT _ t)) (fun _ _ h => h.elim) (fun _ h => h.elim)

/-- **(D334) The `crn = 4` group of `AArch64_SysRegWrite`**, in pipeline's assembly shape (`hGic4`): binders
`hFp ha64 hWd hT hP hS op0 op1 crn crm op2 t ht hAG`, `hAG` narrowed to the instance encoding. -/
public theorem wrapWrite_gic4 {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hWd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (hP : PerfOffAt W sX) (hS : SpmOffAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (hAG : ∀ el : BitVec 2, GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0) (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)) :
    op0 = 3 → crn = 4 → GT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  intro h0 h4
  subst h0 h4
  by_cases hpmr : ((op1 == 0) && (op2 == 0) && (crm == 6)) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hpmr
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpmr
    exact wrapWrite_crn4_pmr hFp ha64 hWd hT hP hS t ht
  · exact wrapWrite_crn4_notPmr hFp ha64 hWd hT hP hS op1 crm op2 t ht hAG (by simpa using hpmr)

end IsaWitness.Std.Cycle.Proof.SysGen
