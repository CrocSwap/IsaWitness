/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSat

namespace IsaWitness.Chip.GB10
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

public theorem cntb_stage_one_safe : SveStageOneSat 0x0420e3e6#32 cntbKey := by
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1b8c) (w := 0x0420e3e6#32)
    (k := cntbKey) (by simp)
  exact sve_stage_one_sat _ _ q eq sel (by decide +kernel)

end IsaWitness.Chip.GB10
