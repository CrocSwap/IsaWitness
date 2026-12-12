/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveAbortFarRecord
public import IsaWitness.Chip.GB10.SveAbortBranch
public import IsaWitness.Chip.GB10.SveAbortEndSyndrome
import all IsaWitness.Std.Cycle.Proof.S6Exception
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.EntrySyncEnd
public import IsaWitness.Chip.GB10.SveExceptionEnd
public import IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public import IsaWitness.Chip.GB10.MemoryExceptionEntry
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import all IsaWitness.Chip.GB10.MemoryExceptionEntry
import IsaWitness.Std.UserView.Agreement.Internal.CycleReads
import IsaWitness.Std.Arch.Exception.SpAlignEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved

import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem sve_trace_far {va : BitVec 64} {acc : AccessDescriptor} {u z : State}
    (trace : SveAbortTrace va acc u.regs z) (dataAcc : (acc.acctype == .AccessType_IFETCH) = false)
    (ready : CycleExecReady u) (mt : MatchesChipFull gb10 u.regs) :
    z.regs.bank_BitVec_64 (farOf z.regs.PSTATE.EL) = va ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = u.regs ∧
      rec.exceptype = .Exception_DataAbort ∧ rec.vaddress = va ∧
      AArch64_TakeException z.regs.PSTATE.EL rec u.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec u.regs._PC 0 before z := by
  obtain ⟨fault,s,_,_,_,_,hr,shape,access,bad,_⟩ := trace
  have phase := Decode.cycleExecReady_sameRegs hr ready
  have matched : MatchesChipFull gb10 s.regs := hr.symm ▸ mt
  have data : (fault.access.acctype == .AccessType_IFETCH) = false := by rw [access]; exact dataAcc
  have user := ((cycleExecReady_iff _).1 phase).1.user
  have core := matchesChip_of_full matched
  have nv2 : featureAt s.regs .FEAT_NV2 = false := featureAt_of_commonFeature core (f := .FEAT_NV2) (by decide)
  have pfar : featureAt s.regs .FEAT_PFAR = false := featureAt_of_commonFeature core (f := .FEAT_PFAR) (by decide)
  obtain ⟨_, beforeHook, ⟨record, kind, noPa, addr, rfl⟩, same, exactRun⟩ :=
    sve_abort_far_record va fault s user shape data nv2 pfar
  let recorded : State := {beforeHook with events := beforeHook.events.push (.takeException (some fault))}
  have log : take_exception (some fault) beforeHook = .ok () recorded := rfl
  have regs : recorded.regs = s.regs := same.1
  rw [exactRun,bind_okS log,el0DataAbortTarget_eq] at bad
  let before := recorded
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have beforeStep := CycleReads.stepReady_same_regs regs step
  have cfg : MatchesChipFull gb10 before.regs := regs.symm ▸ matched
  have targetAt : target =
    undefTarget (el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) := by
    unfold target
    rw [el2Enabled_congr s before regs step.user.noAArch32Above.2.2, regs]
  have ctx : Iesb.EntryCtx target before := by
    rw [targetAt]
    exact branchTargetEntry_ctx before before (same_refl' before) beforeStep.user beforeStep.off
      (featureAt_of_commonFeature (matchesChip_of_full cfg) gb10_no_rme) (gb10_no_tme cfg)
  have quiet := catchQuiet_of_off before before beforeStep.off (same_refl' before)
  have levels : target = 1#2 ∨ target = 2#2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> decide
  have receipt := ((Iesb.takeException_observed target record s.regs._PC 0 before ctx quiet).2
    (.Error_ExceptionTaken ()) z bad).2
  have el : z.regs.PSTATE.EL = target := by
    obtain ⟨_,_,_,_,_,ps,_⟩ := receipt
    simp only [ps,entryPState,apply_ite ProcState.EL,ite_self]
  have far := (Cycle.Proof.s6_exceptionEntry_far target levels record s.regs._PC 0 before ctx quiet
    (.Error_ExceptionTaken ()) z bad).1 (by simp only [reports,kind]; rfl) (by rw [kind]; rfl)
  rw [el,← hr]
  exact ⟨far.trans addr,before,record,regs,kind,addr,bad,receipt⟩

/-- The epilogue retains the full address of the failing byte in FAR. -/
theorem sve_trace_end_far {va : BitVec 64} {acc : AccessDescriptor} {u z final : State}
    (trace : SveAbortTrace va acc u.regs z) (dataAcc : (acc.acctype == .AccessType_IFETCH) = false)
    (ready : CycleExecReady u) (mt : MatchesChipFull gb10 u.regs)
    (ep : CycleEpilogueReady z) (done : userEnd z = .ok () final) :
    final.regs.bank_BitVec_64 (farOf final.regs.PSTATE.EL) = va := by
  have branch := sve_abort_branch trace dataAcc ready mt
  rw [sve_taken_bank ep branch done,(sve_taken_end ep branch done).2.1]
  exact (sve_trace_far trace dataAcc ready mt).1

end IsaWitness.Chip.GB10
end
