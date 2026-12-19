/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Chip.Interface.GB10
import IsaWitness.Chip.GB10.EntryProfile

public section
namespace IsaWitness.Chip.GB10
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- DIT and SSBS are implemented on both core types. Their current PSTATE
values still depend on execution. -/
theorem entryFeatures {r : Regs} (m : MatchesChipFull gb10 r) :
    featureAt r .FEAT_DIT = true ∧ featureAt r .FEAT_SSBS = true :=
  ⟨EntryProfile.feat m .FEAT_DIT true (fun i => by unfold core; split <;> rfl),
   EntryProfile.feat m .FEAT_SSBS true (fun i => by unfold core; split <;> rfl)⟩

end IsaWitness.Chip.GB10
