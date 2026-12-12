/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSat
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

public theorem whilelo_stage_one_safe : SveStageOneSat 0x25221fe0#32 whileloKey := by
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b98) (w := 0x25221fe0#32)
    (k := whileloKey) (by simp)
  exact sve_stage_one_sat _ _ q eq sel (by decide +kernel)

end IsaWitness.Chip.GB10
