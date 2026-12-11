/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Proof.S3ExcCalls
public import IsaWitness.Std.Cycle.Proof.S3Interrupt
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3Interrupt
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcCallEntry
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcCallEntry
public import IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

/-!
# S3 Transported Per-Kind Exception Call Receipts (`s` → `tE`)

Upgrades all 7 assigned `Exc` call theorems from `S3ExcCalls` using `modsys`'s `ReceiptTransport`
and `S3Interrupt.takeException_preserves_edscr`: every call now yields an S6 `Iesb.Receipt` and
`ExceptionOutcome` measured directly from the call-entry state `s` to `tE` (eliminating the
intermediate `before` state), plus `CycleEpilogueReady tE`, `Exception.reportsFar rec.exceptype = false`,
and `Register._EDSCR.get tE.regs = Register._EDSCR.get s.regs`.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Regime IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

theorem transport_exc_call
    (s before t : State) (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (hExec : CycleExecReady s)
    (hLevels : el = 1#2 ∨ el = 2#2)
    (hSame : Drive.Same s before)
    (hNoFar : (ExceptionClass.ofException rec.exceptype).writesFar = false)
    (hRec : Iesb.Receipt Iesb.entrySub el rec ret off before t) :
    Iesb.Receipt Iesb.entrySub el rec ret off s t ∧
    ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t := by
  have hel : el ≠ 0#2 := by rcases hLevels with rfl | rfl <;> decide
  have hRecS0 := receipt_transport [] (List.nil_sublist _) el rec ret off hel s before t
    hExec.1.user.aarch64 hSame.1 hSame.2.1 hSame.2.2.1 hRec
  have hRecS : Iesb.Receipt Iesb.entrySub el rec ret off s t := by
    simpa only [List.append_nil] using hRecS0
  have hElT : t.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRecS
    simp only [hps, entryPState, apply_ite ProcState.EL, ite_self]
  exact ⟨hRecS, (exceptionOutcome_iff _ _ _).2 ⟨el, rec, ret, off, hLevels, rfl, hElT, hRecS, fun hw => by rw [hNoFar] at hw; cases hw⟩⟩

theorem taken_of_handoff_edscr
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
      Iesb.Receipt Iesb.entrySub el rec ret off s t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
      hSync.1.2.2.2.2.1 hSync.2.1 el hLevels hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
  have hEl0 : before.regs.PSTATE.EL = EL0 := by rw [same.1]; exact hExec.1.user.el0
  have hCfgB : EntryLivenessConfig before.regs := same.1 ▸ hSync.1
  have hEncB : before.regs.__ThisInstrEnc ≠ .__T16 := by rw [same.1]; exact hEnc
  obtain ⟨t, hTaken⟩ :=
    takeException_el0_taken el rec ret off before hCtx hQuiet hEl0 hCfgB ⟨hKindL, fun _ => hEncB, hNoPa⟩
  have hObs := (Iesb.takeException_observed el rec ret off before hCtx hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hRec := hObs.2
  have hEp : CycleEpilogueReady t :=
    entry_epilogue_of_exec (cycleExecReady_of_same hExec same) hRec hLevels (fun h2 => by
      have hOn : (el2Enabled before).1 = true :=
        (el2Enabled_congr s before same.1 hExec.1.user.noAArch32Above.2.2).trans (hEl2 h2)
      exact ⟨(el2Enabled before).2, by rw [el2Enabled_run, hOn]⟩)
  have hEdscr : Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
    have hE := takeException_preserves_edscr el hCtx.el_ne0 rec ret off before t hCtx hQuiet hTaken
    rwa [same.1] at hE
  obtain ⟨hRecS, hOutS⟩ := transport_exc_call s before t el rec ret off hExec hLevels same hNoFar hRec
  exact ⟨t, hTaken, hEp, hRecS, hOutS, hEdscr⟩

/-- 1. Transported `AArch64_BranchTargetException` receipt (`s` → `t`) + `_EDSCR` preservation. -/
theorem branchTargetException_call_from_s (va : BitVec 52) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_BranchTarget ∧
      Exception.reportsFar rec.exceptype = false ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 s t ∧
      ExceptionOutcome .otherSync s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  obtain ⟨_, before, ⟨rec, hKind, _, hNoPa, rfl⟩, same, hRouted⟩ :=
    branchTargetException_handoff_with_record va s hExec.1.user.el0 hExec.1.user.noAArch32Above.2.2
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have hLevels : el = 1#2 ∨ el = 2#2 := undefTarget_levels _ _
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .otherSync := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, hRec, hOut, hEdscr⟩ :=
    taken_of_handoff_edscr s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  rw [hCls] at hOut
  exact ⟨t, el, rec, hRouted.trans hTaken, hEp, hLevels, hKind, by rw [hKind]; rfl, hRec, hOut, hEdscr⟩

/-- 2. Transported `AArch64_AdvSIMDFPAccessTrap` receipt (`s` → `t`) + `_EDSCR` preservation. -/
theorem fpAccessTrap_call_from_s (target : BitVec 2) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled s).1 = true)) :
    ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_AdvSIMDFPAccessTrap target s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      (el = 1#2 ∨ el = 2#2) ∧
      (rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨ rec.exceptype = .Exception_Uncategorized) ∧
      Exception.reportsFar rec.exceptype = false ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 s t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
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
  have hRepFar : Exception.reportsFar rec.exceptype = false := by
    rcases hKindDisj with hk | hk <;> (rw [hk]; rfl)
  obtain ⟨t, hTaken, hEp, hRec, hOut, hEdscr⟩ :=
    taken_of_handoff_edscr s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2 hKindL hNoPa hNoFar
  exact ⟨t, el, rec, hRouted.trans hTaken, hEp, hLevels, hKindDisj, hRepFar, hRec, hOut, hEdscr⟩

/-- 3. Transported `AArch64_SoftwareBreakpoint` receipt (`s` → `t`) + `_EDSCR` preservation. -/
theorem softwareBreakpoint_call_from_s (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_SoftwareBreakpoint imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_SoftwareBreakpoint ∧
      Exception.reportsFar rec.exceptype = false ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 s t ∧
      ExceptionOutcome .debug s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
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
  obtain ⟨t, hTaken, hEp, hRec, hOut, hEdscr⟩ :=
    taken_of_handoff_edscr s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  rw [hCls] at hOut
  exact ⟨t, el, rec, hRouted.trans hTaken, hEp, hLevels, hKind, by rw [hKind]; rfl, hRec, hOut, hEdscr⟩

/-- 4. Transported `AArch64_CallSupervisor` receipt (`s` → `t`) + `_EDSCR` preservation. -/
theorem callSupervisor_call_from_s (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hA64 : ThisInstrA64 s.regs) :
    ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_SupervisorCall ∧
      Exception.reportsFar rec.exceptype = false ∧
      Iesb.Receipt Iesb.entrySub el rec (s.regs._PC + 4) 0 s t ∧
      ExceptionOutcome .svc s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    svc_handoff_with_record imm s hExec.1.user hA64 hExec.2 hExec.1.off.mdscr.1
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have hLevels : el = 1#2 ∨ el = 2#2 := undefTarget_levels _ _
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have hEnc : s.regs.__ThisInstrEnc ≠ .__T16 := by unfold ThisInstrA64 at hA64; rw [hA64]; intro h; cases h
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .svc := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, hRec, hOut, hEdscr⟩ :=
    taken_of_handoff_edscr s before el rec (s.regs._PC + 4) 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  rw [hCls] at hOut
  exact ⟨t, el, rec, hRouted.trans hTaken, hEp, hLevels, hKind, by rw [hKind]; rfl, hRec, hOut, hEdscr⟩

/-- 5. Transported `AArch64_CheckForSVCTrap` outcome (`s` → `t`) + `_EDSCR` preservation. -/
theorem checkSupervisorTrap_call_from_s (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    (∃ t, AArch64_CheckForSVCTrap imm s = .ok () t ∧ Drive.Same s t ∧ CycleExecReady t) ∨
    (∃ (t : State) (rec : ExceptionRecord),
      AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      rec.exceptype = .Exception_SupervisorCall ∧
      Exception.reportsFar rec.exceptype = false ∧
      Iesb.Receipt Iesb.entrySub 2#2 rec s.regs._PC 0 s t ∧
      ExceptionOutcome .svc s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs) := by
  obtain ⟨_, before, hOut, same, hRouted⟩ := svcTrap_handoff imm s hExec.1.user
  rcases (trapOutcome_iff s _).1 hOut with rfl | ⟨hEl2On, rec, hKind, hNoPa, rfl⟩
  · exact Or.inl ⟨before, hRouted, same, cycleExecReady_of_same hExec same⟩
  · have hKindL : EntryLivenessKind rec.exceptype := by
      rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
    have hCls : ExceptionClass.ofException rec.exceptype = .svc := by rw [hKind]; rfl
    obtain ⟨t, hTaken, hEp, hRec, hExcOut, hEdscr⟩ :=
      taken_of_handoff_edscr s before 2#2 rec s.regs._PC 0 hExec hSync hEnc same (Or.inr rfl)
        (fun _ => hEl2On) hKindL hNoPa (by rw [hCls]; rfl)
    rw [hCls] at hExcOut
    have hErr : AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) t := by
      rw [hRouted]; simp only [bind, EStateM.bind, EL2, hTaken]
    exact Or.inr ⟨t, rec, hErr, hEp, hKind, by rw [hKind]; rfl, hRec, hExcOut, hEdscr⟩

/-- 6. Transported `AArch64_SystemAccessTrap` receipt (`s` → `t`) + `_EDSCR` preservation. -/
theorem systemAccessTrap_call_from_s (target : BitVec 2) (ec : Int) (s : State)
    (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16)
    (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hTarget : target = 1#2 ∨ (target = 2#2 ∧ (el2Enabled s).1 = true)) :
    ∃ (t : State) (rec : ExceptionRecord),
      AArch64_SystemAccessTrap target ec s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧
      (rec.exceptype = .Exception_Uncategorized ∨
       rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
       rec.exceptype = .Exception_SystemRegisterTrap) ∧
      Exception.reportsFar rec.exceptype = false ∧
      Iesb.Receipt Iesb.entrySub target rec s.regs._PC 0 s t ∧
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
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
  have hRepFar : Exception.reportsFar rec.exceptype = false := by
    rcases hKindDisj with hk | hk | hk <;> (rw [hk]; rfl)
  obtain ⟨t, hTaken, hEp, hRec, hOut, hEdscr⟩ :=
    taken_of_handoff_edscr s before target rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2 hKindL hNoPa hNoFar
  exact ⟨t, rec, hRouted.trans hTaken, hEp, hKindDisj, hRepFar, hRec, hOut, hEdscr⟩

/-- 7. Direct `AArch64_TakeException` receipt (`s` → `t`) + `_EDSCR` preservation. -/
theorem takeException_call_from_s (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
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
      ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t ∧
      Register._EDSCR.get t.regs = Register._EDSCR.get s.regs := by
  have hLevels : el = 1#2 ∨ el = 2#2 := by
    rcases hTarget with rfl | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := by
    intro h2; rcases hTarget with h1 | ⟨_, hOn⟩
    · rw [h1] at h2; cases h2
    · exact hOn
  exact taken_of_handoff_edscr s s el rec ret off hExec hSync hEnc (same_refl' s) hLevels hEl2 hKindL hNoPa hNoFar

/-- Non-vacuous satisfiability witness for all 7 transported call theorems above. -/
theorem s3_excCallsTransport_sat :
    ∃ s : State,
      CycleExecReady s ∧ CycleSynchronousEntryConfig s.regs ∧
      ThisInstrA64 s.regs ∧ s.regs.__ThisInstrEnc ≠ .__T16 :=
  s3_excCalls_sat


end IsaWitness.Std.Cycle.Proof
end
