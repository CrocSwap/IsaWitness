/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SvcElrV
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcCallEntry
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

/-!
# BTI and SVC-trap entries with low Z lanes (pipeline D367 / A40, burn-5)

`branchTargetException_call_from_sV` / `checkSupervisorTrap_call_from_sV`: the transported receipts of
`S3ExcCallsTransport` plus the low 128 bits of every Z register kept, from `vlow_of_entry` (modsys) at the same
`AArch64_TakeException` call that `taken_of_handoff_edscr` exposes. Copies of the originals; nothing changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem branchTargetException_call_from_sV (va : BitVec 52) (s : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord),
      AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ (el = 1#2 ∨ el = 2#2) ∧ rec.exceptype = .Exception_BranchTarget ∧
      Exception.reportsFar rec.exceptype = false ∧ Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 s t ∧
      ExceptionOutcome .otherSync s t ∧ Register._EDSCR.get t.regs = Register._EDSCR.get s.regs ∧
      ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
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
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
      hSync.1.2.2.2.2.1 hSync.2.1 el hLevels hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
  exact ⟨t, el, rec, hRouted.trans hTaken, hEp, hLevels, hKind, by rw [hKind]; rfl, hRec, hOut, hEdscr,
    vlow_of_entry hCtx hQuiet hTaken (fun i => by rw [same.1])⟩

theorem checkSupervisorTrap_call_from_sV (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    (∃ t, AArch64_CheckForSVCTrap imm s = .ok () t ∧ Drive.Same s t ∧ CycleExecReady t) ∨
    (∃ (t : State) (rec : ExceptionRecord),
      AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ rec.exceptype = .Exception_SupervisorCall ∧
      Exception.reportsFar rec.exceptype = false ∧ Iesb.Receipt Iesb.entrySub 2#2 rec s.regs._PC 0 s t ∧
      ExceptionOutcome .svc s t ∧ Register._EDSCR.get t.regs = Register._EDSCR.get s.regs ∧
      ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) := by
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
    have hCtx : Iesb.EntryCtx 2#2 before :=
      exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
        hSync.1.2.2.2.2.1 hSync.2.1 2#2 (Or.inr rfl) (fun _ => hEl2On)
    have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
    exact Or.inr ⟨t, rec, hErr, hEp, hKind, by rw [hKind]; rfl, hRec, hExcOut, hEdscr,
      vlow_of_entry hCtx hQuiet hTaken (fun i => by rw [same.1])⟩

end

end IsaWitness.Std.Cycle.Proof
