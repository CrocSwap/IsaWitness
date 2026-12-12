/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.Std.Cycle.Proof.DcVa.El2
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

private theorem sw_read {W : Footprint} {sX : State} {Is Iw E : State → Prop} {β : Type}
    {k : BitVec 64 → SailM β}
    (hSw : ∀ u : State, ExecInvW W sX u → _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1)
    (hk : ∀ v, _get_PMUSERENR_EL0_Type_SW v = 0#1 → G (ExecInvW W sX) Is Iw E (k v)) :
    G (ExecInvW W sX) Is Iw E (readReg Register.PMUSERENR_EL0 >>= k) :=
  fun s hs => hk _ (hSw s hs) s hs

/-- With PMU access, user enable and software increment off, the first EL0 gate traps. -/
public theorem noNormal_pmswinc {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (hSw : ∀ u : State, ExecInvW W sX u → _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a el op0 op1 crn op2 crm t) := by
  unfold PMSWINC_EL0_SysRegWrite_47242e8bf7a2ab9a
  refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
  refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
  iterate 5 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  simp only [hp, EL0, beq_self_eq_true, ↓reduceIte, bind_assoc]
  refine g_halted_bind ?_
  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind, bind_assoc]
  refine g_bind_feature (f := .FEAT_PMUv3p9) ?_
  cases hf : featureAt sX.regs .FEAT_PMUv3p9
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    refine g_bind_feature (f := .FEAT_PMUv3p9) ?_
    simp only [hf, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
    refine sw_read hSw (fun _ sw => ?_)
    refine g_readPMUSERENR_bind hP (fun _ en _ _ _ _ => ?_)
    simp only [sw, en, BitVec.reduceAppend, beq_self_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    refine g_bind_el2Enabled (fun b hb => ?_)
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
    · simp only [Bool.true_and, pure_bind]
      split
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (trapTarget_of_el2 hb)
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
  · simp only [↓reduceIte, pure_bind, bind_assoc]
    refine g_readPMUSERENR_bind hP (fun _ _ _ _ uen _ => ?_)
    refine sw_read hSw (fun _ sw => ?_)
    refine g_readPMUSERENR_bind hP (fun _ en _ _ _ _ => ?_)
    simp only [uen, sw, en, BitVec.reduceAppend, beq_self_eq_true, ↓reduceIte, pure_bind, bind_assoc]
    refine g_bind_el2Enabled (fun b hb => ?_)
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)
    · simp only [Bool.true_and, pure_bind]
      split
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (trapTarget_of_el2 hb)
      · exact DcVa.g_systemAccessTrap_any hFp ha64 _ _ (Or.inr (Or.inr rfl)) (fun _ _ => Or.inl rfl)


/-- The PMSWINC selector misses three segments, then traps at its handler. -/
public theorem pmswincNoOk {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (hSw : ∀ u : State, ExecInvW W sX u → _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1) :
    ∀ t : Int, 0 ≤ t ∧ t ≤ 31 → ∀ el : BitVec 2,
      G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
        (AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 3 2 0) (integer_subrange 9 3 0)
          (integer_subrange 4 2 0) (integer_subrange 12 3 0) t) := by
  intro t _ el
  change G _ _ _ _ (AArch64_AutoGen_SysRegWrite el 3#2 3#3 9#4 4#3 12#4 t)
  simp (config := {decide := true}) only [AArch64_AutoGen_SysRegWrite, AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1, AArch64_AutoGen_SysRegWrite__seg2,
    AArch64_AutoGen_SysRegWrite__seg3, ↓reduceIte, pure_bind]
  exact g_bind (Is := fun _ => False)
    (g_bind (Is := fun _ => False) (noNormal_pmswinc hFp ha64 hP hSw el _ _ _ _ _ t) (fun _ _ h => h.elim))
    (fun _ _ h => h.elim)

end IsaWitness.Std.Cycle.Proof.SysGen
