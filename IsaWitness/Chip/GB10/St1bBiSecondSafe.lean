/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSat

namespace IsaWitness.Chip.GB10
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

public theorem st1bBi_second_safe : SveStageOneSat 0xe401e401#32 st1bBiKey := by
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1bac) (w := 0xe401e401#32)
    (k := st1bBiKey) (by simp)
  exact sve_stage_one_sat _ _ q eq sel (by decide +kernel)

end IsaWitness.Chip.GB10
