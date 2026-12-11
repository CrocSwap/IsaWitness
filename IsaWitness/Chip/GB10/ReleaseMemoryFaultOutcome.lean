/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MemoryExceptionEntry
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import all IsaWitness.Chip.GB10.MemoryExceptionEntry
import IsaWitness.Std.UserView.Agreement.Internal.CycleReads
import IsaWitness.Std.Arch.Exception.SpAlignEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem memoryFaultEntry_outcome (s before : State) (regs : before.regs = s.regs)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) (record : ExceptionRecord)
    (recordReady : EntryLivenessRecord before.regs record) :
    let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
    ∃ after, AArch64_TakeException target record s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) after ∧ CycleEpilogueReady after := by
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  change ∃ after, AArch64_TakeException target record s.regs._PC 0 before =
    .error (.User (.Error_ExceptionTaken ())) after ∧ CycleEpilogueReady after
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have beforeStep := CycleReads.stepReady_same_regs regs step
  have beforePhase : CycleExecReady before := (cycleExecReady_iff _).2 ⟨beforeStep, regs.symm ▸ security⟩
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
  have enables : target = EL2 → ∃ u, EL2Enabled () before = .ok true u := by
    intro at2
    rw [targetAt] at at2
    have query := el2Enabled_run before
    rw [undefTarget_el2 _ _ at2] at query
    exact ⟨_, query⟩
  exact ⟨after, taken, entry_epilogue_of_exec beforePhase receipt levels enables⟩

/-- The actual GB10 data-abort entry retains epilogue readiness after the fault event. -/
theorem gb10_dataAbort_outcome (va : BitVec 64) (fault : FaultRecord) (s : State)
    (phase : CycleExecReady s) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) final ∧
      CycleEpilogueReady final := by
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
  obtain ⟨after, actual, epilogue⟩ := memoryFaultEntry_outcome s recorded regs phase matched record recordReady
  rw [← el0DataAbortTarget_eq] at actual
  exact ⟨after, exactRun.trans ((bind_okS log).trans actual), epilogue⟩

/-- The actual GB10 stack-alignment exception reaches an epilogue-ready state. -/
theorem gb10_spAlignmentFault_outcome (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) final ∧
      CycleEpilogueReady final := by
  have user := ((cycleExecReady_iff _).1 phase).1.user
  obtain ⟨_, before, ⟨record, kind, _, _, noPa, rfl⟩, frame, exactRun⟩ :=
    spAlignmentFault_handoff_with_record s user.el0 user.noAArch32Above.2.2
  have noLength : ¬ EntryReportReadsLength record.exceptype := by
    simp [entryReportReadsLength_iff, kind]
  have recordReady : EntryLivenessRecord before.regs record :=
    EntryLivenessRecord.intro (by simp [entryLivenessKind_iff, kind]) (fun h => False.elim (noLength h)) noPa
  obtain ⟨after, actual, epilogue⟩ := memoryFaultEntry_outcome s before frame.1 phase matched record recordReady
  exact ⟨after, exactRun.trans actual, epilogue⟩

end IsaWitness.Chip.GB10
end
