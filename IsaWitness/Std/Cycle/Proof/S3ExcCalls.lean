/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcCallEntry
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcTrapEntry
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SystemTrapClasses
public import IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.Ldr
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcCallEntry
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

/-!
# S3 Per-Kind Exception Call Receipts & `CallOK` Witnesses

Standalone call-level theorems for our assigned `Exc` constructors:
1. `branchTargetException_call_taken` (`AArch64_BranchTargetException`)
2. `fpAccessTrap_call_taken` (`AArch64_AdvSIMDFPAccessTrap`)
3. `softwareBreakpoint_call_taken` (`AArch64_SoftwareBreakpoint`)
4. `callSupervisor_call_taken` (`AArch64_CallSupervisor`)
5. `checkSupervisorTrap_call_outcome` (`AArch64_CheckForSVCTrap`)
6. `systemAccessTrap_call_taken` (`AArch64_SystemAccessTrap`)
7. `takeException_call_taken` (`AArch64_TakeException`)

Each theorem produces `.error (.User (.Error_ExceptionTaken ())) t` (or `.ok () t ∧ CycleExecReady t`
for `AArch64_CheckForSVCTrap`), `CycleEpilogueReady t` (for `ct-1`'s `CallOK`), and an S6
`Iesb.Receipt` + `ExceptionOutcome` from a `Drive.Same`-related pre-entry state `before` (ready for
`modsys`'s `Iesb.receipt_transport`).
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! ## Shared Helpers -/

private theorem debugOff_of_same {s before : State}
    (off : Debug.Off s) (same : Drive.Same s before) : Debug.Off before :=
  { mdscr := same.1.symm ▸ off.mdscr
    noHalt :=
      { edscr := by
          obtain ⟨w, hw, h1, h2, h3⟩ := off.noHalt.edscr
          exact ⟨w, fun t ht => hw t (same_trans' same ht), h1, h2, h3⟩
        edeccr := fun t ht => off.noHalt.edeccr t (same_trans' same ht)
        edecr := same.1.symm ▸ off.noHalt.edecr }
    speOff := fun t ht => off.speOff t (same_trans' same ht)
    speIdle := by change before.regs.bank_Bool .SPESampleInFlight = false; rw [same.1]; exact off.speIdle
    brbeOff := fun t ht => by rw [same.1]; exact off.brbeOff t (same_trans' same ht) }

theorem cycleExecReady_of_same {s before : State}
    (hExec : CycleExecReady s) (same : Drive.Same s before) : CycleExecReady before := by
  refine ⟨⟨debugOff_of_same hExec.1.off same, userCtx_congr hExec.1.user same.1, ?_, ?_⟩, ?_⟩
  · change CycleReady before.regs; rw [same.1]; exact hExec.1.cycle
  · change BttNotReset before.regs; rw [same.1]; exact hExec.1.btt
  · exact ⟨by unfold featureAt; rw [same.1]; exact hExec.2.1,
      by have h := hExec.2.2.1; unfold haveEL featureAt at h ⊢; rw [same.1]; exact h,
      by change _get_SCR_EL3_Type_NS (before.regs.bank_BitVec_64 .SCR_EL3) = 1#1; rw [same.1]; exact hExec.2.2.2⟩

theorem execConfig_of_ready {s : State}
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs) :
    ReadyBtiStep.ExecutionConfig s.regs :=
  { el0 := hExec.1.user.el0
    aarch64 := hExec.1.user.aarch64
    aa64el0 := hExec.1.user.aa64el0
    noAArch32Above := hExec.1.user.noAArch32Above
    implementationParameters := hSync.1.2.2.2.2.2.2.2.2 }

theorem el2Enabled_of_el2At {s : State} (user : Debug.UserCtx s)
    (h : SimdAccess.el2At s.regs = true) : (el2Enabled s).1 = true := by
  have h1 := IsaWitness.Std.Mem.el2_run s.regs user.noAArch32Above user.aa64el0 s rfl
  have h2 := el2Enabled_run s
  rw [h1] at h2
  injection h2 with heq _
  rw [← heq]; exact h

private theorem taken_of_handoff
    (s before : State) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (same : Drive.Same s before)
    (hLevels : el = 1#2 ∨ el = 2#2)
    (hEl2 : el = 2#2 → (el2Enabled s).1 = true)
    (hKindL : EntryLivenessKind rec.exceptype)
    (hNoPa : rec.pavalid = false)
    (hNoFar : (ExceptionClass.ofException rec.exceptype).writesFar = false) :
    ∃ t, AArch64_TakeException el rec ret off before = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Iesb.Receipt Iesb.entrySub el rec ret off before t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) before t := by
  have user : Debug.UserCtx s := hExec.1.user
  have hOff : Debug.Off s := hExec.1.off
  have noRme : featureAt s.regs .FEAT_RME = false := hSync.1.2.2.2.2.1
  have noTme : featureAt s.regs .FEAT_TME = false := hSync.2.1
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_halted s before same user (haltedAt_of_off hOff) noRme noTme el hLevels hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hOff same
  have hEl0B : before.regs.PSTATE.EL = 0#2 := by rw [same.1]; exact user.el0
  have hCfgB : EntryLivenessConfig before.regs := same.1 ▸ hSync.1
  have hLenL : EntryReportReadsLength rec.exceptype → before.regs.__ThisInstrEnc ≠ .__T16 := by
    intro _; rw [same.1]; exact hEnc
  obtain ⟨t, hTaken⟩ := takeException_el0_taken el rec ret off before hCtx hQuiet
    hEl0B hCfgB ⟨hKindL, hLenL, hNoPa⟩
  have hObs := (Iesb.takeException_observed el rec ret off before hCtx hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hExecB : CycleExecReady before := cycleExecReady_of_same hExec same
  have hRouteEl2 : el = EL2 → ∃ u, EL2Enabled () before = .ok true u := by
    intro h2
    have hOnS : (el2Enabled s).1 = true := hEl2 h2
    have hEq := el2Enabled_congr s before same.1 user.noAArch32Above.2.2
    have hRun := el2Enabled_run before
    rw [hEq, hOnS] at hRun
    exact ⟨_, hRun⟩
  have hEp : CycleEpilogueReady t := entry_epilogue_of_exec hExecB hObs.2 hLevels hRouteEl2
  have hElT : t.regs.PSTATE.EL = el := by
    obtain ⟨q, _, -, -, -, hps, -⟩ := hObs.2
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hOut : ExceptionOutcome (ExceptionClass.ofException rec.exceptype) before t := by
    rw [exceptionOutcome_iff]
    exact ⟨el, rec, ret, off, hLevels, rfl, hElT, hObs.2, fun hf => by rw [hNoFar] at hf; cases hf⟩
  exact ⟨t, hTaken, hEp, hObs.2, hOut⟩

/-! ## 1. Branch Target Exception (`AArch64_BranchTargetException`) -/

/-- Standalone call-level receipt and epilogue-readiness theorem for `AArch64_BranchTargetException`. -/
theorem branchTargetException_call_taken (va : BitVec 52) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    ∃ (t before : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Drive.Same s before ∧
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_BranchTarget ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 before t ∧
      ExceptionOutcome .otherSync before t := by
  obtain ⟨_, before, ⟨rec, hKind, _, hNoPa, rfl⟩, same, hRouted⟩ :=
    branchTargetException_handoff_with_record va s hExec.1.user.el0 hExec.1.user.noAArch32Above.2.2
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have hLevels : el = 1#2 ∨ el = 2#2 := undefTarget_levels _ _
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .otherSync := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, hRec, hOut⟩ :=
    taken_of_handoff s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  rw [hCls] at hOut
  exact ⟨t, before, el, rec, hRouted.trans hTaken, hEp, same, hLevels, hKind, hRec, hOut⟩

/-! ## 2. AdvSIMD / FP Access Trap (`AArch64_AdvSIMDFPAccessTrap`) -/

/-- Standalone call-level receipt and epilogue-readiness theorem for `AArch64_AdvSIMDFPAccessTrap`. -/
theorem fpAccessTrap_call_taken (target : BitVec 2) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled s).1 = true)) :
    ∃ (t before : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_AdvSIMDFPAccessTrap target s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Drive.Same s before ∧
      (el = 1#2 ∨ el = 2#2) ∧
      (rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨ rec.exceptype = .Exception_Uncategorized) ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 before t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) before t := by
  obtain ⟨_, before, ⟨rec, el, hRoute, _, hNoPa, rfl⟩, same, hRouted⟩ :=
    fpAccessTrap_handoff target s (execConfig_of_ready hExec hSync)
  have hLevels : el = 1#2 ∨ el = 2#2 := by
    rcases hRoute with ⟨rfl, _, _⟩ | ⟨rfl, _⟩
    · exact Or.inr rfl
    · rcases hTarget with rfl | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := by
    intro h2
    rcases hRoute with ⟨_, hAt, _⟩ | ⟨rfl, _⟩
    · exact el2Enabled_of_el2At hExec.1.user hAt
    · rcases hTarget with h1 | ⟨_, hOn⟩
      · rw [h1] at h2; cases h2
      · exact hOn
  have hKindDisj : rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨ rec.exceptype = .Exception_Uncategorized := by
    rcases hRoute with ⟨_, _, hk⟩ | ⟨_, hk⟩
    · exact Or.inr hk
    · exact Or.inl hk
  have hKindL : EntryLivenessKind rec.exceptype := by
    rcases hKindDisj with hk | hk <;> (rw [hk]; exact (entryLivenessKind_iff _).2 (by simp))
  have hNoFar : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rcases hKindDisj with hk | hk <;> (rw [hk]; rfl)
  obtain ⟨t, hTaken, hEp, hRec, hOut⟩ :=
    taken_of_handoff s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2 hKindL hNoPa hNoFar
  exact ⟨t, before, el, rec, hRouted.trans hTaken, hEp, same, hLevels, hKindDisj, hRec, hOut⟩

/-! ## 3. Software Breakpoint (`AArch64_SoftwareBreakpoint`) -/

/-- Standalone call-level receipt and epilogue-readiness theorem for `AArch64_SoftwareBreakpoint`. -/
theorem softwareBreakpoint_call_taken (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    ∃ (t before : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_SoftwareBreakpoint imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Drive.Same s before ∧
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_SoftwareBreakpoint ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 before t ∧
      ExceptionOutcome .debug before t := by
  obtain ⟨_, before, ⟨rec, hKind, _, hNoPa, rfl⟩, same, hRouted⟩ :=
    softwareBreakpoint_handoff imm s (execConfig_of_ready hExec hSync)
  let el := breakpointTarget s.regs
  have hLevels : el = 1#2 ∨ el = 2#2 := by
    unfold el breakpointTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := by
    intro h2; unfold el breakpointTarget at h2
    cases hAt : SimdAccess.el2At s.regs
    · simp [hAt, EL1] at h2
    · exact el2Enabled_of_el2At hExec.1.user hAt
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .debug := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, hRec, hOut⟩ :=
    taken_of_handoff s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  rw [hCls] at hOut
  exact ⟨t, before, el, rec, hRouted.trans hTaken, hEp, same, hLevels, hKind, hRec, hOut⟩

/-! ## 4. Supervisor Call (`AArch64_CallSupervisor`) -/

/-- Standalone call-level receipt and epilogue-readiness theorem for `AArch64_CallSupervisor`. -/
theorem callSupervisor_call_taken (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hA64 : ThisInstrA64 s.regs) :
    ∃ (t before : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Drive.Same s before ∧
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_SupervisorCall ∧
      Iesb.Receipt Iesb.entrySub el rec (s.regs._PC + 4) 0 before t ∧
      ExceptionOutcome .svc before t := by
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    svc_handoff_with_record imm s hExec.1.user hA64 hExec.2 hExec.1.off.mdscr.1
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have hLevels : el = 1#2 ∨ el = 2#2 := undefTarget_levels _ _
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have hEnc : s.regs.__ThisInstrEnc ≠ .__T16 := by unfold ThisInstrA64 at hA64; rw [hA64]; intro h; cases h
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .svc := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, hRec, hOut⟩ :=
    taken_of_handoff s before el rec (s.regs._PC + 4) 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  rw [hCls] at hOut
  exact ⟨t, before, el, rec, hRouted.trans hTaken, hEp, same, hLevels, hKind, hRec, hOut⟩

/-! ## 5. SVC Trap Check (`AArch64_CheckForSVCTrap`) -/

/-- Standalone call-level outcome theorem for `AArch64_CheckForSVCTrap`: either returns `.ok () t`
preserving `CycleExecReady` (and `Drive.Same s t`), or traps to EL2 as `.svc` with
`CycleEpilogueReady t` and an S6 receipt. -/
theorem checkSupervisorTrap_call_outcome (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    (∃ t, AArch64_CheckForSVCTrap imm s = .ok () t ∧ Drive.Same s t ∧ CycleExecReady t) ∨
    (∃ (t before : State) (rec : ExceptionRecord),
      AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Drive.Same s before ∧
      rec.exceptype = .Exception_SupervisorCall ∧
      Iesb.Receipt Iesb.entrySub 2#2 rec s.regs._PC 0 before t ∧
      ExceptionOutcome .svc before t) := by
  obtain ⟨_, before, hOut, same, hRouted⟩ := svcTrap_handoff imm s hExec.1.user
  rcases (trapOutcome_iff s _).1 hOut with rfl | ⟨hEl2On, rec, hKind, hNoPa, rfl⟩
  · exact Or.inl ⟨before, hRouted, same, cycleExecReady_of_same hExec same⟩
  · have hKindL : EntryLivenessKind rec.exceptype := by
      rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
    have hCls : ExceptionClass.ofException rec.exceptype = .svc := by rw [hKind]; rfl
    obtain ⟨t, hTaken, hEp, hRec, hExcOut⟩ :=
      taken_of_handoff s before 2#2 rec s.regs._PC 0 hExec hSync hEnc same (Or.inr rfl)
        (fun _ => hEl2On) hKindL hNoPa (by rw [hCls]; rfl)
    rw [hCls] at hExcOut
    have hErr : AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) t := by
      rw [hRouted]; simp only [bind, EStateM.bind, EL2, hTaken]
    exact Or.inr ⟨t, before, rec, hErr, hEp, same, hKind, hRec, hExcOut⟩

/-! ## 6. System Access Trap (`AArch64_SystemAccessTrap`) -/

/-- Standalone call-level receipt and epilogue-readiness theorem for `AArch64_SystemAccessTrap`
on the EL0-reachable trap classes (`ec = 0`, `7`, or `24`). -/
theorem systemAccessTrap_call_taken (target : BitVec 2) (ec : Int) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled s).1 = true))
    (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ (t before : State) (rec : ExceptionRecord),
      AArch64_SystemAccessTrap target ec s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Drive.Same s before ∧
      (rec.exceptype = .Exception_Uncategorized ∨ rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
        rec.exceptype = .Exception_SystemRegisterTrap) ∧
      Iesb.Receipt Iesb.entrySub target rec s.regs._PC 0 before t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) before t := by
  have hUpper : target ≠ EL0 := by rcases hTarget with rfl | ⟨rfl, _⟩ <;> decide
  have hAvail : haveEL s.regs target = true := by
    rcases hTarget with rfl | ⟨rfl, hOn⟩
    · rfl
    · exact el2Enabled_haveEL s hOn
  obtain ⟨_, before, ⟨rec, hKindDisj, hNoPa, rfl⟩, same, hRouted⟩ :=
    systemTrapClasses_handoff target ec s hExec.1.user.el0 hUpper hAvail
      hExec.1.user.aarch64 hExec.1.user.aa64el0 hEc
  have hLevels : target = 1#2 ∨ target = 2#2 := by
    rcases hTarget with rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hEl2 : target = 2#2 → (el2Enabled s).1 = true := by
    intro h2; rcases hTarget with h1 | ⟨_, hOn⟩
    · rw [h1] at h2; cases h2
    · exact hOn
  have hKindL : EntryLivenessKind rec.exceptype := by
    rcases hKindDisj with hk | hk | hk <;> (rw [hk]; exact (entryLivenessKind_iff _).2 (by simp))
  have hNoFar : (ExceptionClass.ofException rec.exceptype).writesFar = false := by
    rcases hKindDisj with hk | hk | hk <;> (rw [hk]; rfl)
  obtain ⟨t, hTaken, hEp, hRec, hOut⟩ :=
    taken_of_handoff s before target rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2 hKindL hNoPa hNoFar
  exact ⟨t, before, rec, hRouted.trans hTaken, hEp, same, hKindDisj, hRec, hOut⟩

/-! ## 7. Direct `AArch64_TakeException` Call -/

/-- Standalone call-level receipt and epilogue-readiness theorem for a direct `AArch64_TakeException`
call (non-FAR-writing exception class). -/
theorem takeException_call_taken (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (hTarget : el = 1#2 ∨ (el = 2#2 ∧ (el2Enabled s).1 = true))
    (hKindL : EntryLivenessKind rec.exceptype)
    (hNoPa : rec.pavalid = false)
    (hNoFar : (ExceptionClass.ofException rec.exceptype).writesFar = false) :
    ∃ t, AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      Iesb.Receipt Iesb.entrySub el rec ret off s t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t := by
  have hLevels : el = 1#2 ∨ el = 2#2 := by
    rcases hTarget with rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := by
    intro h2; rcases hTarget with h1 | ⟨_, hOn⟩
    · rw [h1] at h2; cases h2
    · exact hOn
  exact taken_of_handoff s s el rec ret off hExec hSync hEnc (same_refl' s) hLevels hEl2 hKindL hNoPa hNoFar

/-! ## Satisfiability Witness -/

/-- Shared non-vacuous satisfiability witness for all 7 exception-call theorems above. -/
theorem s3_excCalls_sat :
    ∃ s : State,
      CycleExecReady s ∧ CycleSynchronousEntryConfig s.regs ∧
      ThisInstrA64 s.regs ∧ s.regs.__ThisInstrEnc ≠ .__T16 := by
  let s : State := { witStateLdr with regs := { witStateLdr.regs with __ThisInstrEnc := .__A64 } }
  have hSame : s.regs.bank_BitVec_32 = witStateLdr.regs.bank_BitVec_32 ∧
      s.regs.bank_BitVec_64 = witStateLdr.regs.bank_BitVec_64 ∧
      s.regs.bank_Bool = witStateLdr.regs.bank_Bool ∧
      s.regs.bank_Int = witStateLdr.regs.bank_Int ∧
      s.regs.PSTATE = witStateLdr.regs.PSTATE ∧
      s.regs.FeatureImpl = witStateLdr.regs.FeatureImpl := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- witStateLdr already has __ThisInstrEnc = __A64? Let's use witStateLdr directly if default is __A64!
  refine ⟨witStateLdr,
    ⟨userReadyCycle_to_stepReady witStateLdr_userReadyCycle (fun h => by cases h), witRegsLdr_nonSecure⟩,
    witRegsLdr_syncCfg, rfl, fun h => by cases h⟩


end IsaWitness.Std.Cycle.Proof
end
