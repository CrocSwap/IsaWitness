/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischargeState
public import IsaWitness.Chip.GB10.CycleOutcomeWitness
public import IsaWitness.Chip.GB10.ThisInstrA64Witness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.Discharge
import all IsaWitness.Chip
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Chip.GB10.CycleOutcomeWitness
import all IsaWitness.Chip.GB10.ReleaseDischargeState
public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10

theorem gb10_vhe_state_inputs {s : State} (same : s.regs = (vheWitness (-1)).regs) :
    MatchesChipFull gb10 s.regs ∧ ReleasePeCensus s ∧ ReleaseVheControls s ∧ ReleaseEl0Cut s := by
  have sample : MatchesChipCensus gb10 s.regs := same.symm ▸ vheWitnessMatches (-1)
  have host := vheWitnessShape (-1)
  have attrs := vheWitnessMairReady (-1)
  have step := CycleReads.stepReady_same_regs same vheWitness_stepReady
  refine ⟨sample.full, ?_, ?_, ?_⟩
  · obtain ⟨i, ident, _, measurements⟩ := sample
    exact ⟨i, ident, measurements⟩
  · refine ⟨same.symm ▸ host.hcr, same.symm ▸ host.tcr, same.symm ▸ vheWitnessTcrT1sz (-1),
      same.symm ▸ host.sctlr, same.symm ▸ host.mair, ?_, same.symm ▸ host.scr⟩
    intro i hi
    rw [same]
    exact ⟨(attrs i hi).1, (attrs i hi).2.2⟩
  · exact ⟨step.user.el0, step.user.aarch64, step.off, step.cycle.emulatorOff, step.cycle.edesrZero, step.btt⟩

theorem gb10_vhe_discharge_state {s : State} (same : s.regs = (vheWitness (-1)).regs) :
    ReleaseStateDischarge s := by
  obtain ⟨matched, sample, host, cut⟩ := gb10_vhe_state_inputs same
  exact gb10_release_state_discharge matched sample host cut

private noncomputable def changedCount : State :=
  let s := vheWitness (-1)
  {s with regs := Register.NUM_PMU_COUNTERS.set 32 s.regs}

/-- The compatibility profile and EL0/A64 hold with an out-of-range model PMU count. -/
theorem gb10_full_does_not_supply_pmu :
    ∃ s : State, MatchesChipFull gb10 s.regs ∧ s.regs.PSTATE.EL = 0#2 ∧
      s.regs.PSTATE.nRW = 0#1 ∧ ¬ PmuCountersWellFormed s.regs := by
  obtain ⟨pe, matched, imp⟩ := (vheWitnessMatches (-1)).full
  refine ⟨changedCount, ⟨pe, ?_, ?_⟩, rfl, rfl, ?_⟩
  · exact ⟨matched.1, matched.2.1, matched.2.2⟩
  · exact ⟨imp.1, imp.2⟩
  · change ¬ (0 ≤ (32 : Int) ∧ (32 : Int) ≤ 31)
    decide

end IsaWitness.Chip.GB10
end
