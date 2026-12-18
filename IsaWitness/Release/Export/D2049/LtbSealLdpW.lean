/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LtbSealLdp
public import IsaWitness.Release.Export.S3EntryOfFrame
/-!
# `Release.Export.D2049.LtbSealLdpW`: D2049 joint witness of `S3EntryOfFrame.entry_of_frame`

At the real sealed entry `LtbSealWitnessR2.stS` (phasec's `WitnessR.stR`): the start and the
successful user cycle of the card's word 0 (`ldp x8, x11, [x1, #8]`, `LtbSealLdp.ldp0_cycle`)
and the word's rebuild obligation (`LtbSealLdp.hav0`), for every lawful `real`.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Release.Export.D2049.LtbSealLdpW
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL

/-- D2049 joint witness of `S3EntryOfFrame.entry_of_frame` at `LtbSealWitnessR2.stS`. -/
theorem w_entry_of_frame : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (w : BitVec 32) (sF : State),
      Start real inv s c acc w sF ∧ FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w ∧
        UserCycle real inv s t := by
  intro real _ _
  obtain ⟨t, ⟨c, acc, sF, B⟩, hcyc, -⟩ := LtbSealLdp.ldp0_cycle real
  exact ⟨_, _, t, c, acc, _, sF, B, LtbSealLdp.hav0, hcyc⟩

end IsaWitness.Release.Export.D2049.LtbSealLdpW
