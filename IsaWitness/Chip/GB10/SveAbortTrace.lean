/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

private theorem memoryFaultEntry_trace (s before : State) (regs : before.regs = s.regs)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) (record : ExceptionRecord)
    (recordReady : EntryLivenessRecord before.regs record) :
    let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
    ∃ after, AArch64_TakeException target record s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) after ∧ (target = EL1 ∨ target = EL2) ∧ after.regs.PSTATE.EL = target ∧
      Iesb.Receipt Iesb.entrySub target record s.regs._PC 0 before after := by
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  change ∃ after, AArch64_TakeException target record s.regs._PC 0 before =
    .error (.User (.Error_ExceptionTaken ())) after ∧ (target = EL1 ∨ target = EL2) ∧ after.regs.PSTATE.EL = target ∧
      Iesb.Receipt Iesb.entrySub target record s.regs._PC 0 before after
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
  obtain ⟨after, taken⟩ := takeException_el0_taken target record s.regs._PC 0 before ctx quiet
    beforeStep.user.el0 (entryLivenessConfig_of_matches cfg) recordReady
  have receipt := ((Iesb.takeException_observed target record s.regs._PC 0 before ctx quiet).2
    (.Error_ExceptionTaken ()) after taken).2
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> simp
  have hEl : after.regs.PSTATE.EL = target := by
    obtain ⟨_,_,_,_,_,hps,_⟩ := receipt
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  exact ⟨after,taken,levels,hEl,receipt⟩

/-- Data abort from a specific byte access, including the fault hook and
the actual exception entry, ending at the same decoder state. -/
@[expose] def SveAbortTrace (va : BitVec 64) (acc : AccessDescriptor) (r : Regs) (final : State) : Prop :=
  ∃ (fault : FaultRecord) (s hook recorded : State) (record : ExceptionRecord) (target : BitVec 2),
    s.regs = r ∧ TranslationFaultShape fault ∧ fault.access = acc ∧
    AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final ∧
    hook.regs = r ∧ take_exception (some fault) hook = .ok () recorded ∧
    record.exceptype = .Exception_DataAbort ∧ (target = EL1 ∨ target = EL2) ∧
    AArch64_TakeException target record r._PC 0 recorded = .error (.User (.Error_ExceptionTaken ())) final ∧
    final.regs.PSTATE.EL = target ∧ Iesb.Receipt Iesb.entrySub target record r._PC 0 recorded final

theorem gb10_dataAbort_trace (va : BitVec 64) (fault : FaultRecord) (s : State)
    (phase : CycleExecReady s) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final ∧
      SveAbortTrace va fault.access s.regs final := by
  have user := ((cycleExecReady_iff _).1 phase).1.user
  have core := matchesChip_of_full matched
  have nv2 : featureAt s.regs .FEAT_NV2 = false := featureAt_of_commonFeature core (f := .FEAT_NV2) (by decide)
  have pfar : featureAt s.regs .FEAT_PFAR = false := featureAt_of_commonFeature core (f := .FEAT_PFAR) (by decide)
  obtain ⟨_, beforeHook, ⟨record, kind, noPa, rfl⟩, same, exactRun⟩ :=
    dataAbort_handoff_with_record va fault s user shape data nv2 pfar
  let recorded : State := {beforeHook with events := beforeHook.events.push (.takeException (some fault))}
  have log : take_exception (some fault) beforeHook = .ok () recorded := rfl
  have regs : recorded.regs = s.regs := same.1
  have encoding : ThisInstrA64 recorded.regs := regs.symm ▸ latch
  have recordReady : EntryLivenessRecord recorded.regs record :=
    EntryLivenessRecord.intro ((entryLivenessKind_iff _).2
      (.inl (.inr (.inr (.inr (.inr (.inr (.inl kind)))))))) (fun _ => encoding.not_t16) noPa
  obtain ⟨after,actual,levels,hEl,receipt⟩ := memoryFaultEntry_trace s recorded regs phase matched record recordReady
  have step := actual
  rw [← el0DataAbortTarget_eq] at step
  exact ⟨after,exactRun.trans ((bind_okS log).trans step),fault,s,beforeHook,recorded,record,_,
    rfl,shape,rfl,exactRun.trans ((bind_okS log).trans step),same.1,log,kind,levels,actual,hEl,receipt⟩

end IsaWitness.Chip.GB10
end
