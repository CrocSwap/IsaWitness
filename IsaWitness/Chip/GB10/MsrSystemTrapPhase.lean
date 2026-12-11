/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrRegisterOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorSystemTrap
public import IsaWitness.Std.Arch.Exception.VectorAccessEntry
import all IsaWitness.Chip.GB10.MsrRegisterOutcome
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

private theorem vectorEntry_outcome (target : BitVec 2) (record : ExceptionRecord) (s before : State)
    (same : Drive.Same s before) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (levels : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (enabled : target = EL2 → (el2Enabled s).1 = true)
    (kind : record.exceptype = .Exception_SVEAccessTrap ∨ record.exceptype = .Exception_SMEAccessTrap) (noPa : record.pavalid = false) :
    ∃ final, AArch64_TakeException target record s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have notZero : target ≠ EL0 := by rcases levels with eq | eq | eq <;> rw [eq] <;> decide
  have has2 := (gb10_core_l1_features matched).2.2.1
  have has3 := (gb10_core_l1_features matched).2.2.2.1
  have available : Regime.haveEL s.regs target = true := by
    rcases levels with eq | eq | eq <;> rw [eq] <;>
      simp [Regime.haveEL, EL0, EL1, EL2, EL3, has2, has3]
  have ctx := exceptionEntry_ctx_of_available s before same step.user (haltedAt_of_off step.off)
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched)
    target notZero available enabled
  have quiet := catchQuiet_of_off s before step.off same
  obtain ⟨final, actual⟩ := takeVectorAccessException_el0_taken _ record s.regs._PC 0 before ctx quiet
    (same.1 ▸ step.user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched)
    kind ((same.1 ▸ encoding).not_t16) noPa
  have receipt := ((Iesb.takeException_observed target record s.regs._PC 0 before ctx quiet).2
    (.Error_ExceptionTaken ()) final actual).2
  have entryPhase : CycleExecReady before := (cycleExecReady_iff before).2
    ⟨stepReady_of_same same step, same.1 ▸ security⟩
  have route (at2 : target = EL2) : ∃ u, EL2Enabled () before = .ok true u := by
    have query := el2Enabled_run before
    rw [el2Enabled_congr s before same.1 step.user.noAArch32Above.2.2, enabled at2] at query
    exact ⟨_, query⟩
  exact ⟨final, actual, entry_epilogue_of_exec_at entryPhase receipt levels route⟩

theorem gb10_msrSystemTrap_ready (target : BitVec 2) (ec : Int) (s : IsaWitness.Std.State)
    (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (level : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (el2 : target = EL2 → (el2Enabled s).1 = true)
    (supported : (ec = 0 ∨ ec = 7 ∨ ec = 24) ∨ ec = 25 ∨ ec = 29) :
    ∃ final, AArch64_SystemAccessTrap target ec s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  rcases supported with ordinary | vector
  · exact systemTrapClasses_ready target ec s phase encoding matched level el2 ordinary
  have user := ((cycleExecReady_iff _).1 phase).1.user
  have nonzero : target ≠ EL0 := by rcases level with h | h | h <;> rw [h] <;> decide
  have has2 := (gb10_core_l1_features matched).2.2.1
  have has3 := (gb10_core_l1_features matched).2.2.2.1
  have available : haveEL s.regs target = true := by
    rcases level with h | h | h <;> rw [h] <;> simp [haveEL, EL0, EL1, EL2, EL3, has2, has3]
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ :=
    vectorSystemTrap_handoff target ec s user.el0 nonzero available vector
  obtain ⟨final, took, done⟩ := vectorEntry_outcome target record s before same phase encoding matched
    level el2 kind noPa
  exact ⟨final, routed.trans took, done⟩


end IsaWitness.Chip.GB10
end

