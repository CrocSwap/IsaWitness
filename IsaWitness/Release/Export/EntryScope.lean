/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.EntryScopeDefs
import IsaWitness.Chip.Export.DeploymentFacts

public section
namespace IsaWitness.Release
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Clearing SEE preserves each control and the feature table. -/
theorem entryScope (s : State) (m : MatchesChipFull gb10 s.regs) (h : EntryScopeFields s) :
    CfgScope (seeReset s) := by
  have pie := gb10Feat m .FEAT_S1PIE false (fun i => by unfold core; split <;> rfl)
  have poe := gb10Feat m .FEAT_S1POE false (fun i => by unfold core; split <;> rfl)
  exact ⟨beq_iff_eq.mpr h.enSpm, beq_iff_eq.mpr h.pmuSw, pie, poe, beq_iff_eq.mpr h.tdcc⟩

end IsaWitness.Release
