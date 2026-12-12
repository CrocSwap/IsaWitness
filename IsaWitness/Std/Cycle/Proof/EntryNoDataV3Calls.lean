/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SvcElrV
public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcCallEntry
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

/-!
# Synchronous call entries add no V3 data (queue row A46 EntryNoDataV3, burn-5)

For the supervisor call, the branch-target exception and the EL2 SVC trap, from the call state `s`: the taken run
ends at `t` with `EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []`, from the actual
`AArch64_TakeException` call the handoff routes to (`entry_noDataV3`). Same handoff prefix as `S3SvcCallsV`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem callSupervisor_noDataV3 (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs) (hA64 : ThisInstrA64 s.regs) :
    ∃ t, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧
      EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    svc_handoff_with_record imm s hExec.1.user hA64 hExec.2 hExec.1.off.mdscr.1
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have hLevels : el = 1#2 ∨ el = 2#2 := undefTarget_levels _ _
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have hEnc : s.regs.__ThisInstrEnc ≠ .__T16 := by unfold ThisInstrA64 at hA64; rw [hA64]; intro h; cases h
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .svc := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, -, -⟩ :=
    taken_of_handoff s before el rec (s.regs._PC + 4) 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
      hSync.1.2.2.2.2.1 hSync.2.1 el hLevels hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
  exact ⟨t, hRouted.trans hTaken, hEp, entry_noDataV3 same hCtx hQuiet hTaken⟩

theorem branchTargetException_noDataV3 (va : BitVec 52) (s : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    ∃ t, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧
      EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨_, before, ⟨rec, hKind, _, hNoPa, rfl⟩, same, hRouted⟩ :=
    branchTargetException_handoff_with_record va s hExec.1.user.el0 hExec.1.user.noAArch32Above.2.2
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have hLevels : el = 1#2 ∨ el = 2#2 := undefTarget_levels _ _
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .otherSync := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, -, -, -⟩ :=
    taken_of_handoff_edscr s before el rec s.regs._PC 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
      hSync.1.2.2.2.2.1 hSync.2.1 el hLevels hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
  exact ⟨t, hRouted.trans hTaken, hEp, entry_noDataV3 same hCtx hQuiet hTaken⟩

theorem checkSupervisorTrap_noDataV3 (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs)
    (hEnc : s.regs.__ThisInstrEnc ≠ .__T16) :
    (∃ t, AArch64_CheckForSVCTrap imm s = .ok () t ∧ Drive.Same s t ∧ CycleExecReady t) ∨
    (∃ t, AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧
      EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = []) := by
  obtain ⟨_, before, hOut, same, hRouted⟩ := svcTrap_handoff imm s hExec.1.user
  rcases (trapOutcome_iff s _).1 hOut with rfl | ⟨hEl2On, rec, hKind, hNoPa, rfl⟩
  · exact Or.inl ⟨before, hRouted, same, cycleExecReady_of_same hExec same⟩
  · have hKindL : EntryLivenessKind rec.exceptype := by
      rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
    have hCls : ExceptionClass.ofException rec.exceptype = .svc := by rw [hKind]; rfl
    obtain ⟨t, hTaken, hEp, -, -, -⟩ :=
      taken_of_handoff_edscr s before 2#2 rec s.regs._PC 0 hExec hSync hEnc same (Or.inr rfl)
        (fun _ => hEl2On) hKindL hNoPa (by rw [hCls]; rfl)
    have hErr : AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) t := by
      rw [hRouted]; simp only [bind, EStateM.bind, EL2, hTaken]
    have hCtx : Iesb.EntryCtx 2#2 before :=
      exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
        hSync.1.2.2.2.2.1 hSync.2.1 2#2 (Or.inr rfl) (fun _ => hEl2On)
    have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
    exact Or.inr ⟨t, hErr, hEp, entry_noDataV3 same hCtx hQuiet hTaken⟩

end

end IsaWitness.Std.Cycle.Proof
