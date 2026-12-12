/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmevCntStop
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.PmevTypeStop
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

variable {W : Footprint} {sX : State}

private theorem selType {k : Bool → SailM Unit}
    (hk : G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX) (k false)) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      ((do
        let x ← readReg Register.PMSELR_EL0
        let b ← pure ((_get_PMSELR_EL0_Type_SEL x).toNat != 31)
        if b = true then do
          let y ← readReg Register.PMSELR_EL0
          pure ((_get_PMSELR_EL0_Type_SEL y).toNat ≥b 31)
        else pure false) >>= k) := by
  intro s hs
  have h : ∀ v : BitVec 5, (if (v.toNat != 31) = true then (v.toNat ≥b 31) else false) = false := by decide
  have r := h (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs))
  have rr : ∀ u : State, (readReg Register.PMSELR_EL0 : SailM (BitVec 64)) u = .ok (Register.PMSELR_EL0.get u.regs) u := fun _ => rfl
  split at r
  · rename_i he
    simp only [rr, EStateM.bind, EStateM.pure, Bind.bind, Pure.pure, he, ↓reduceIte, r]
    exact hk s hs
  · rename_i he
    simp only [rr, EStateM.bind, EStateM.pure, Bind.bind, Pure.pure, he, ↓reduceIte]
    exact hk s hs

private theorem noType (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (el : BitVec 2) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (PMXEVTYPER_EL0_SysRegRead_822f8e38c465529c el 3#2 3#3 9#4 1#3 13#4 t) := by
  refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
  refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
  refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  refine g_readPMUSERENR_bind hP (fun _ en _ _ _ _ => ?_)
  iterate 4 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  refine selType ?_
  simp only [hp, en, EL0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  exact typeGate hFp ha64 hP _ _ _

private theorem cntResult (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (el : BitVec 2) (t : Int) :
    G (ExecInvW W sX) (fun u => ExecInvW W sX u ∧ featureAt sX.regs .FEAT_FGT = false)
      (ExecW sX) (ExcTakenDone W sX)
      (PMXEVCNTR_EL0_SysRegRead_52bf82e65ceb6b97 el 3#2 3#3 9#4 2#3 13#4 t) := by
  refine g_readPSTATE_bind (fun s hs => ((cycleExecReady_iff s).1 hs.1.1.1).1.user.el0) (fun ps hp => ?_)
  refine g_bind_same (g_of_ps ps_edscrRead) (fun _ => ?_)
  iterate 6 refine g_bind_same (g_of_ps (ps_readReg _)) (fun _ => ?_)
  simp only [hp, EL0, beq_self_eq_true, ↓reduceIte]
  split
  · refine g_bind_feature (f := .FEAT_FGT) ?_
    cases hf : featureAt sX.regs .FEAT_FGT
    · exact g_pure _ (fun _ hs => ⟨hs, rfl⟩)
    · intro s hs
      exact ⟨by simp [AllowedExc, IsUNDEFINED], by simpa [IsExceptionTaken] using hs.1.1⟩
  · refine g_post (Is := fun _ => False) (fun _ h => h.elim) ?_
    exact cntGate hFp ha64 hP _ _ _

public theorem pmxevTypeNoOk (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (t : Int) (el : BitVec 2) :
    G (ExecInvW W sX) (fun _ => False)
      (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 1#3 13#4 t) := by
  simp only [AArch64_AutoGen_SysRegRead, AArch64_AutoGen_SysRegRead__seg0,
    AArch64_AutoGen_SysRegRead__seg1, AArch64_AutoGen_SysRegRead__seg2,
    AArch64_AutoGen_SysRegRead__seg3, AArch64_AutoGen_SysRegRead__seg4,
    AArch64_AutoGen_SysRegRead__seg5, BitVec.reduceBEq, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, Bool.true_and, ↓reduceIte, pure_bind, bind_assoc]
  exact g_bind (noType hFp ha64 hP el t) (fun _ => g_pure _ (fun _ h => h))

public theorem pmxevCntResult (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (t : Int) (el : BitVec 2) :
    G (ExecInvW W sX) (fun u => ExecInvW W sX u ∧ featureAt sX.regs .FEAT_FGT = false)
      (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 2#3 13#4 t) := by
  simp only [AArch64_AutoGen_SysRegRead, AArch64_AutoGen_SysRegRead__seg0,
    AArch64_AutoGen_SysRegRead__seg1, AArch64_AutoGen_SysRegRead__seg2,
    AArch64_AutoGen_SysRegRead__seg3, AArch64_AutoGen_SysRegRead__seg4,
    AArch64_AutoGen_SysRegRead__seg5, BitVec.reduceBEq, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, Bool.true_and, ↓reduceIte, pure_bind, bind_assoc]
  exact g_bind (cntResult hFp ha64 hP el t) (fun _ => g_pure _ (fun _ h => h))

/-- At selector 31 the counter can return early when FGT is absent. -/
public theorem pmxevNoOk (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hP : PerfOffAt W sX)
    (hF : featureAt sX.regs .FEAT_FGT = true) (t op2 : Int) (ho : op2 = 1 ∨ op2 = 2) (el : BitVec 2) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el 3#2 3#3 9#4 (integer_subrange op2 2 0) 13#4 t) := by
  rcases ho with rfl | rfl
  · exact pmxevTypeNoOk hFp ha64 hP t el
  · exact g_post (fun _ h => Bool.noConfusion (h.2.symm.trans hF)) (pmxevCntResult hFp ha64 hP t el)

end IsaWitness.Std.Cycle.Proof.SysGen
