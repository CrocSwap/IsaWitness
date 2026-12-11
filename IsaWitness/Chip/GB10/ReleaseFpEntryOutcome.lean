/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

/-- The exact exception entry supplies both the architectural unwind and its epilogue state. -/
theorem gb10_routedEntry_outcome (target : BitVec 2) (record : ExceptionRecord) (s before : State)
    (same : Drive.Same s before) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (levels : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (enabled : target = EL2 → (el2Enabled s).1 = true)
    (kind : EntryLivenessKind record.exceptype) (noPa : record.pavalid = false) :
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
  obtain ⟨final, actual⟩ := takeException_el0_taken _ record s.regs._PC 0 before ctx quiet
    (same.1 ▸ step.user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched)
    (EntryLivenessRecord.intro kind (fun _ => (same.1 ▸ encoding).not_t16) noPa)
  have receipt := ((Iesb.takeException_observed target record s.regs._PC 0 before ctx quiet).2
    (.Error_ExceptionTaken ()) final actual).2
  have entryPhase : CycleExecReady before := (cycleExecReady_iff before).2
    ⟨stepReady_of_same same step, same.1 ▸ security⟩
  have route (at2 : target = EL2) : ∃ u, EL2Enabled () before = .ok true u := by
    have query := el2Enabled_run before
    rw [el2Enabled_congr s before same.1 step.user.noAArch32Above.2.2, enabled at2] at query
    exact ⟨_, query⟩
  exact ⟨final, actual, entry_epilogue_of_exec_at entryPhase receipt levels route⟩

theorem gb10_fpAccessTrap_outcome (requested : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (possible : requested = EL1 ∨ (requested = EL2 ∧ el2At s.regs = true) ∨
      (requested = EL3 ∧ hasEL3 s.regs = true)) :
    ∃ final, AArch64_AdvSIMDFPAccessTrap requested s =
      .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  obtain ⟨_, before, ⟨record, actual, kind, _, noPa, rfl⟩, same, exactRoute⟩ :=
    fpAccessTrap_handoff requested s cfg
  rcases kind with ⟨rfl, enabled, kind⟩ | ⟨rfl, kind⟩
  · obtain ⟨final, terminal, epilogue⟩ := gb10_routedEntry_outcome EL2 record s before same phase encoding matched
      (.inr (.inl rfl)) (fun _ => (el2At_eq s cfg).symm ▸ enabled)
      ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
    exact ⟨final, exactRoute.trans terminal, epilogue⟩
  · have target : actual = EL1 ∨ actual = EL2 ∨ actual = EL3 := by
      rcases possible with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have enabled (isEL2 : actual = EL2) : (el2Enabled s).1 = true := by
      subst actual
      rcases possible with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact (el2At_eq s cfg).symm ▸ h
      · exact absurd h (by decide)
    obtain ⟨final, terminal, epilogue⟩ := gb10_routedEntry_outcome _ record s before same phase encoding matched
      target enabled ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
    exact ⟨final, exactRoute.trans terminal, epilogue⟩


/-- A sticky FPSR write retains execution readiness. A trapped exception retains epilogue readiness. -/
theorem gb10_fpProcessException_outcome (except : FPExc) (ctrl : BitVec 64) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    AvoidsSErrorAt (FPProcessException except ctrl) s ∧ NoSee (FPProcessException except ctrl s) ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady (FPProcessException except ctrl s) := by
  rcases fpProcessException_handoff_or_sticky except ctrl s cfg with normal | path
  · obtain ⟨t, actual, regs, _⟩ := normal
    exact cycleDecodeOutcome_of_ok actual
      (IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs regs
        (cycleExecReady_fpsr s phase t.regs.FPSR))
  · obtain ⟨_, before, ⟨record, kind, _, noPa, rfl⟩, same, actual⟩ := path
    have supported := target_supported s cfg (hcrTge s.regs)
    obtain ⟨final, terminal, epilogue⟩ := gb10_routedEntry_outcome _ record s before same phase encoding matched
      supported.1 supported.2 ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
    exact cycleDecodeOutcome_of_taken (actual.trans terminal) epilogue


theorem gb10_fpAccessOutcome (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) : DecoderOutcome (AArch64_CheckFPEnabled ()) s := by
  refine fpAccessReady_of_sourceTraps s cfg phase ?_
  intro el t same possible
  have tPhase := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs same.1 phase
  have route : el = EL1 ∨ (el = EL2 ∧ el2At t.regs = true) ∨ (el = EL3 ∧ hasEL3 t.regs = true) := by
    rwa [same.1]
  exact gb10_fpAccessTrap_outcome el t (same.1 ▸ cfg) tPhase (same.1 ▸ encoding) (same.1 ▸ matched) route

theorem gb10_advSimdOutcome (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) : DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) s := by
  have noSme : featureAt s.regs .FEAT_SME = false :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  exact advSimdOutcome_of_fpOutcome s cfg (gb10_fpAccessOutcome s cfg phase encoding matched)
    (by simp only [streaming, noSme, Bool.false_and])


/-- The signed GB10 VHE fixture also runs the epilogue at EL3 with the step-advance flag set. -/
theorem gb10_vhe_el3_epilogue :
    let s := vheWitness (-1)
    let entered := {s with regs := {s.regs with PSTATE := {s.regs.PSTATE with EL := EL3}, ShouldAdvanceSS := true}}
    ∃ t, userEnd entered = .ok () t := by
  let s := vheWitness (-1)
  let entered := {s with regs := {s.regs with PSTATE := {s.regs.PSTATE with EL := EL3}, ShouldAdvanceSS := true}}
  apply userEnd_ok_of_ready
  refine (cycleEpilogueReady_iff entered).2 ⟨?_, fun _ => (cycleEndRouting_iff entered).2 ?_⟩
  · decide +kernel
  · have shape := vheWitnessShape (-1)
    obtain ⟨aa64, _, _, has3, _, no1, no2, no3, _⟩ := gb10_core_l1_features shape.hardware.full
    refine ⟨featureAt_of_commonFeature (matchesChip_of_full shape.hardware.full) gb10_no_rme,
      ?_, shape.nonSecure, ⟨no1,no2,no3⟩, aa64, ?_, vheWitness_off.mdscr.1⟩
    · change Regime.haveEL s.regs EL3 = true
      simpa [Regime.haveEL, EL0, EL1, EL2, EL3] using
        (Or.inl has3 : featureAt s.regs .FEAT_AA64EL3 = true ∨ featureAt s.regs .FEAT_AA32EL3 = true)
    · intro two
      have ne : EL3 ≠ EL2 := by decide
      exact (ne two).elim


end IsaWitness.Chip.GB10
end
