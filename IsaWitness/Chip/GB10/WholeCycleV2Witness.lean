/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitTdccCycle
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
public section

/-- Non-vacuity of the whole-cycle wrapper premises: a concrete GB10 state meets
`L1CycleStartPremises357S fullInventory` and `CfgScope` and completes a real cycle to a
non-EL0 state. The same witness refutes `EntryOffsetFP`, so the structure-load
`StructureEntry` disjunct is necessary. -/
theorem wholeCycleV2_premises_sat (real : Type) [SailReal real] :
    ∃ s c a t, L1CycleStartPremises357S fullInventory s c a ∧ CfgScope s ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
      ¬ EntryOffsetFP s t := by
  obtain ⟨s, c, a, t, start, cfg, _, _, hc, nz, _, _, _, no, _⟩ := scopedCycleTraceSat real
  exact ⟨s, c, a, t, start, cfg, hc, nz, no⟩

end
end IsaWitness.Chip.GB10.LaneSplit
