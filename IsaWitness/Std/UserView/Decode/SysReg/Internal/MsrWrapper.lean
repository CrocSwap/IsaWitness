/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrSeg01
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrSeg23
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrSeg45
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrSeg67

public section

/-! Full `AArch64_SysRegWrite` EL0 preservation (`KeepsA64EL0`, `KeepsBtt`, `ResultOK`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem KAAuto.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
  ka_steps_no_unfold

#ka_gen ArmFull.Functions.X_read
#ka_gen ArmFull.Functions.X_set
#ka_gen ArmFull.Functions.CheckOSUnlockCatch
#ka_gen ArmFull.Functions.DBGOSLSR_read
#ka_gen ArmFull.Functions.DBGOSLSR_write
#ka_gen ArmFull.Functions.DBGDSCRext_read
#ka_gen ArmFull.Functions.DBGDSCRext_write
#ka_gen ArmFull.Functions.DBGDSCRint_read
#ka_gen ArmFull.Functions.DBGDSCRint_write
#ka_gen ArmFull.Functions.DBGDTR_EL0_read__1
#ka_gen ArmFull.Functions.EDSCR_write
#ka_gen ArmFull.Functions.AArch64_ClearEventCounters
#ka_gen ArmFull.Functions.AArch64_PMUSwIncrement
#ka_gen ArmFull.Functions.PMUCounterMask
#ka_gen ArmFull.Functions.CurrentSecurityState
#ka_gen ArmFull.Functions.GetNumEventCounters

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
/-- Syntactically check that the goal is `KeepsA64EL0ME (liftM (AArch64_AutoGen_SysRegWrite ...) >>= _)`
before applying `ka_bindME_undef`, avoiding `isDefEq` unfolding on other binds. -/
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
  guard (inner.getAppFn.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWrite)
  evalTactic (← `(tactic| exact ka_bindME_undef $h))

theorem KAAuto.ArmFull.Functions.AArch64_SysRegWrite
    (op0 op1 crn crm op2 t : Int) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  by_cases hreset : op0 = 3 ∧ crn = 12 ∧ crm = 0 ∧ op2 = 2 ∧ (op1 = 0 ∨ op1 = 4 ∨ op1 = 6)
  · rcases hreset with ⟨rfl, rfl, rfl, rfl, rfl | rfl | rfl⟩
    · unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
      repeat' (first
        | ka_rmr_bind (fun s h0 => autoGen_rmr1_err _ _ s h0)
        | ka_step_no_unfold)
    · unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
      repeat' (first
        | ka_rmr_bind (fun s h0 => autoGen_rmr2_err _ _ s h0)
        | ka_step_no_unfold)
    · unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
      repeat' (first
        | ka_rmr_bind (fun s h0 => autoGen_rmr3_err _ _ s h0)
        | ka_step_no_unfold)
  · have hnotreset : ∀ b : Bool,
        ((((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) &&
          (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) && b) = false := by
      intro b
      by_cases h1 : op0 = 3 <;> by_cases h2 : crn = 12 <;> by_cases h3 : crm = 0 <;>
        by_cases h4 : op2 = 2 <;> by_cases h5 : op1 = 0 <;> by_cases h6 : op1 = 4 <;>
        by_cases h7 : op1 = 6
      all_goals simp_all
    unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
    apply ka_runSME
    ka_steps_no_unfold
    all_goals (exfalso; rename_i hbad; rw [hnotreset] at hbad; exact Bool.false_ne_true hbad)

/-- Full `AArch64_SysRegWrite` preserves `Branchtypetaken ≠ RESET` from `StepReady`. -/
theorem sysRegWrite_btt (op0 op1 crn crm op2 t : Int) (s : State) (ready : StepReady s) :
    KeepsBtt (AArch64_SysRegWrite op0 op1 crn crm op2 t) s :=
  keepsBtt_of_a64EL0_stepReady (KAAuto.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t) ready

/-- Full `AArch64_SysRegWrite` satisfies `ResultOK` from `StepReady` given `NoME`. -/
theorem sysRegWrite_resultOK_of_noME (op0 op1 crn crm op2 t : Int) (s : State) (ready : StepReady s)
    (noME : NoME (AArch64_SysRegWrite op0 op1 crn crm op2 t) s) :
    ResultOK (AArch64_SysRegWrite op0 op1 crn crm op2 t s) :=
  resultOK_of_a64EL0_stepReady (KAAuto.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t) ready noME


end IsaWitness.Std.UserView.Decode
end
