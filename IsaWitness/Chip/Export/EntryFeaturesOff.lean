/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
import IsaWitness.Chip.GB10.EntryProfile

public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Neither GB10 core type implements NV2, GCS or the PMUv3 instruction counter. -/
theorem entryFeaturesOff {r : Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_NV2 = false ∧ featureAt r .FEAT_GCS = false ∧
    featureAt r .FEAT_PMUv3_ICNTR = false :=
  ⟨EntryProfile.feat m .FEAT_NV2 false (fun i => by unfold core; split <;> rfl),
   EntryProfile.feat m .FEAT_GCS false (fun i => by unfold core; split <;> rfl),
   EntryProfile.feat m .FEAT_PMUv3_ICNTR false (fun i => by unfold core; split <;> rfl)⟩

end IsaWitness.Chip.GB10
