/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrSeg01
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrSeg23
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrSeg45
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrSeg67
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0TryCatch

public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.KaReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

/-! Full `AArch64_SysRegWrite` EL0 preservation (`KeepsA64EL0`, `KeepsBtt`, `ResultOK`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode

#replay_table ka_p0 [
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch32_GetNumEventCountersAccessible,
    #[4, 4, 15, 21, 4, 61, 4, 3, 4, 7, 1, 0, 5, 61, 7, 5, 4, 7, 2, 4, 3, 7, 2, 4, 5, 4, 61, 4, 5,
      4, 9, 7, 4, 61, 7, 1, 4, 5, 7, 4, 61, 4, 7, 7, 5, 4, 61, 60, 60, 7, 7, 7, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite,
    #[4, 61, 5, 4, 61, 5, 4, 61, 5, 4, 61, 5, 4, 61, 5, 4, 61, 5, 4, 61, 5, 61, 7, 7, 7, 7, 7, 7,
      7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_ClearEventCounters,
    #[4, 61, 5, 1, 1, 1, 4, 40, 4, 28, 4, 9, 4, 11, 1, 7, 1, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.AArch64_PMUSwIncrement,
    #[4, 4, 9, 4, 7, 5, 4, 9, 7, 7, 5, 7, 4, 61, 5, 1, 1, 1, 4, 40, 4, 28, 5, 4, 61, 1, 7, 1, 7,
      1, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.CheckOSUnlockCatch,
    #[4, 4, 61, 1, 0, 5, 7, 4, 61, 4, 7, 5, 4, 9, 7, 7, 5, 4, 4, 9, 7, 2, 4, 7, 2, 5, 4, 61, 5,
      4, 9, 11, 7, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGDSCRext_read,
    #[4, 9, 4, 9, 1, 4, 61, 1, 4, 61, 1, 4, 61, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGDSCRext_write,
    #[1, 4, 9, 4, 11, 4, 61, 4, 61, 4, 61, 4, 61, 4, 61, 4, 61, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGDSCRint_read,
    #[4, 9, 4, 9, 1, 4, 9, 1, 4, 9, 1, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGDSCRint_write,
    #[1, 4, 9, 4, 11, 4, 9, 4, 11, 4, 9, 4, 11, 4, 9, 4, 11, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGDTR_EL0_read__1,
    #[4, 9, 4, 61, 4, 5, 4, 9, 1, 7, 4, 61, 5, 4, 9, 1, 7, 4, 9, 1, 7, 4, 61, 5, 4, 9, 1, 7, 4,
      61, 5, 4, 9, 1, 7, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGOSLSR_read,
    #[4, 9, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.DBGOSLSR_write,
    #[1, 4, 9, 4, 11, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.EDSCR_write,
    #[1, 4, 9, 4, 11, 11]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HDCR_read,
    #[4, 9, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HaveDoPD,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HavePMUv3,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.HavePMUv3ICNTR,
    #[61]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMEVTYPER_read,
    #[4, 9, 1, 4, 9, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMUCounterMask,
    #[4, 4, 15, 21, 4, 61, 4, 5, 61, 61, 1, 4, 28, 4, 28, 1, 1, 4, 4, 61, 5, 61, 7, 1, 7]),
  (IsaWitness.Std.UserView.Decode.KAAuto.ArmFull.Functions.PMUEvent__2,
    #[4, 61, 5, 7, 4, 61, 5, 4, 28, 4, 61, 5, 4, 9, 4, 9, 11, 7, 4, 28, 4, 9, 5, 4, 28, 4, 9, 4,
      9, 11, 7])]
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) :=
      by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
  ka_replay_with [] []

/-- v10 (patch 012): the restoring wrapper around the AutoGen handler (`ka_restoringXt`, R6). -/
theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) (b : Bool) (v : BitVec 64) :
    KeepsA64EL0
        (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt el op0 op1 CRn op2 CRm t b
         v) :=
  ka_restoringXt b v (KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t)

#prop_gen ArmFull.Functions.X_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.X_set IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.CheckOSUnlockCatch IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGOSLSR_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGOSLSR_write IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGDSCRext_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGDSCRext_write IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGDSCRint_read IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGDSCRint_write IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.DBGDTR_EL0_read__1 IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.EDSCR_write IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.AArch64_ClearEventCounters IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.AArch64_PMUSwIncrement IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.PMUCounterMask IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.CurrentSecurityState IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]
#prop_gen ArmFull.Functions.GetNumEventCounters IsaWitness.Std.UserView.Decode.KeepsA64EL0
    IsaWitness.Std.UserView.Decode.KAAuto by ka_replay_with [] [(ev_unfold_head)]

private theorem autoGen_rmr1_err (el : BitVec 2) (t : Int) (s : State)
    (h0 : s.regs.PSTATE.EL = 0#2) :
    AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 0 2 0)
      (integer_subrange 12 3 0) (integer_subrange 2 2 0) (integer_subrange 0 3 0) t s =
      .error (.User (.Error_Undefined ())) s := by
  have h1 : integer_subrange 3 1 0 = 3#2 := by rfl
  have h2 : integer_subrange 0 2 0 = 0#3 := by rfl
  have h3 : integer_subrange 12 3 0 = 12#4 := by rfl
  have h4 : integer_subrange 2 2 0 = 2#3 := by rfl
  have h5 : integer_subrange 0 3 0 = 0#4 := by rfl
  rw [h1, h2, h3, h4, h5]
  have hr : RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el 3#2 0#3 12#4 2#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
    have level : (Register.PSTATE.get s.regs).EL = 0#2 := h0
    simp only [RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6, bind, EStateM.bind, readReg,
      PreSail.readReg_apply, pure, EStateM.pure, level, EL1, BitVec.reduceBEq, Bool.false_eq_true,
      ite_false]
    rfl
  simp (config := {decide := true}) only [
    AArch64_AutoGen_SysRegWrite, AArch64_AutoGen_SysRegWrite__seg0,
    ite_false, ite_true, bind, EStateM.bind, pure, hr]

private theorem autoGen_rmr2_err (el : BitVec 2) (t : Int) (s : State)
    (h0 : s.regs.PSTATE.EL = 0#2) :
    AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 4 2 0)
      (integer_subrange 12 3 0) (integer_subrange 2 2 0) (integer_subrange 0 3 0) t s =
      .error (.User (.Error_Undefined ())) s := by
  have h1 : integer_subrange 3 1 0 = 3#2 := by rfl
  have h2 : integer_subrange 4 2 0 = 4#3 := by rfl
  have h3 : integer_subrange 12 3 0 = 12#4 := by rfl
  have h4 : integer_subrange 2 2 0 = 2#3 := by rfl
  have h5 : integer_subrange 0 3 0 = 0#4 := by rfl
  rw [h1, h2, h3, h4, h5]
  have hr : RMR_EL2_SysRegWrite_fb0b01388c042301 el 3#2 4#3 12#4 2#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
    have level : (Register.PSTATE.get s.regs).EL = 0#2 := h0
    simp only [RMR_EL2_SysRegWrite_fb0b01388c042301, bind, EStateM.bind, readReg,
      PreSail.readReg_apply, pure, EStateM.pure, level, EL1, EL2, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.false_and, ite_false]
    rfl
  simp (config := {decide := true}) only [
    AArch64_AutoGen_SysRegWrite, AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1,
    ite_false, ite_true, bind, EStateM.bind, pure, EStateM.pure, hr]

private theorem autoGen_rmr3_err (el : BitVec 2) (t : Int) (s : State)
    (h0 : s.regs.PSTATE.EL = 0#2) :
    AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0) (integer_subrange 6 2 0)
      (integer_subrange 12 3 0) (integer_subrange 2 2 0) (integer_subrange 0 3 0) t s =
      .error (.User (.Error_Undefined ())) s := by
  have h1 : integer_subrange 3 1 0 = 3#2 := by rfl
  have h2 : integer_subrange 6 2 0 = 6#3 := by rfl
  have h3 : integer_subrange 12 3 0 = 12#4 := by rfl
  have h4 : integer_subrange 2 2 0 = 2#3 := by rfl
  have h5 : integer_subrange 0 3 0 = 0#4 := by rfl
  rw [h1, h2, h3, h4, h5]
  have hr : RMR_EL3_SysRegWrite_d2303115883d7964 el 3#2 6#3 12#4 2#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
    have level : (Register.PSTATE.get s.regs).EL = 0#2 := h0
    simp only [RMR_EL3_SysRegWrite_d2303115883d7964, bind, EStateM.bind, readReg,
      PreSail.readReg_apply, pure, EStateM.pure, level, EL3, BitVec.reduceBEq,
      Bool.false_eq_true, ite_false]
    rfl
  simp (config := {decide := true}) only [
    AArch64_AutoGen_SysRegWrite, AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1, AArch64_AutoGen_SysRegWrite__seg2,
    AArch64_AutoGen_SysRegWrite__seg3, AArch64_AutoGen_SysRegWrite__seg4,
    ite_false, ite_true, bind, EStateM.bind, pure, EStateM.pure, hr]

open Lean Elab Tactic Meta in
/-- Syntactically check that the goal is `KeepsA64EL0ME (liftM
    (AArch64_AutoGen_SysRegWriteRestoringXt ...) >>= _)`
(v10) before applying `ka_bindME_err`, avoiding `isDefEq` unfolding on other binds. -/
elab "ka_rmr_bind " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  guard (t.getAppFn.isConstOf ``IsaWitness.Std.UserView.Decode.KeepsA64EL0ME)
  let prog := t.getAppArgs.back!.consumeMData
  guard (prog.getAppFn.isConstOf ``Bind.bind)
  let args := prog.getAppArgs
  guard (args.size >= 5)
  let lhs := args[args.size - 2]!.consumeMData
  guard (lhs.getAppFn.isConstOf ``liftM || lhs.getAppFn.isConstOf ``MonadLiftT.monadLift ||
         lhs.getAppFn.isConstOf ``MonadLift.monadLift)
  let inner := lhs.getAppArgs.back!.consumeMData
  guard (inner.getAppFn.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt)
  evalTactic (← `(tactic| exact ka_bindME_err (restoringXt_undef _ _ $h)))

theorem KAAuto.ArmFull.Functions.AArch64_SysRegWrite
    (op0 op1 crn crm op2 t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  by_cases hreset : op0 = 3 ∧ crn = 12 ∧ crm = 0 ∧ op2 = 2 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6)
  · obtain ⟨rfl, rfl, rfl, rfl, hop⟩ := hreset
    have denied (el : BitVec 2) (s : State) (h : s.regs.PSTATE.EL = 0#2) :
        _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el (integer_subrange 3 1 0)
          (integer_subrange op1 2 0) (integer_subrange 12 3 0) (integer_subrange 2 2 0)
          (integer_subrange 0 3 0) t s =
          .error (.User (.Error_Undefined ())) s := by
      rcases hop with rfl | rfl | rfl
      · exact autoGen_rmr1_err el t s h
      · exact autoGen_rmr2_err el t s h
      · exact autoGen_rmr3_err el t s h
    unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
    apply ka_runSME
    repeat' (first
      | ka_rmr_bind (fun s h0 => denied _ s h0)
      | ka_step_no_unfold)
  · have hnotreset : ∀ b : Bool,
        ((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) &&
          (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 ==
              2)) && (crm == 0)) && b) = false := by
      intro b
      apply Bool.eq_false_iff.mpr
      intro yes
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at yes
      obtain ⟨⟨⟨⟨⟨ha, hn⟩, hb⟩, hd⟩, hm⟩, _⟩ := yes
      exact hreset ⟨ha, hn, hm, hd, hb.elim (Or.inr ∘ Or.symm) Or.inl⟩
    unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
    apply ka_runSME
    ka_steps_no_unfold
    all_goals (exfalso; rename_i hbad; rw [hnotreset] at hbad; exact Bool.false_ne_true hbad)

/-- Full `AArch64_SysRegWrite` preserves `Branchtypetaken ≠ RESET` from `StepReady`. -/
theorem sysRegWrite_btt (op0 op1 crn crm op2 t : Int) (s : State) (ready : StepReady s) :
    KeepsBtt (AArch64_SysRegWrite op0 op1 crn crm op2 t) s :=
  keepsBtt_of_a64EL0_stepReady (KAAuto.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t)
      ready

/-- Full `AArch64_SysRegWrite` satisfies `ResultOK` from `StepReady` given `NoME`. -/
theorem sysRegWrite_resultOK_of_noME (op0 op1 crn crm op2 t : Int) (s : State) (ready : StepReady s)
    (noME : NoME (AArch64_SysRegWrite op0 op1 crn crm op2 t) s) :
    ResultOK (AArch64_SysRegWrite op0 op1 crn crm op2 t s) :=
  resultOK_of_a64EL0_stepReady (KAAuto.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t)
      ready noME


end IsaWitness.Std.UserView.Decode
end
