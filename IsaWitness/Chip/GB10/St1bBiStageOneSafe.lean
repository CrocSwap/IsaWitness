/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSat
public import IsaWitness.Chip.GB10.SveLibcSelect

open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The inventory word at offset 0xa1ba8 has a mapped single-cycle witness.
The fetch address in that witness is independent of the inventory offset. -/
public theorem st1b_bi_stage_one_safe :
    (∃ q : Query, q.word = 0xe400e000#32 ∧ q.floor = -1 ∧
      (decoder Empty).select q = some st1bBiKey) ∧
    SveStageOneSat 0xe400e000#32 st1bBiKey := by
  obtain ⟨q,eq,floor,sel,_⟩ := SveLibc.selected_at
    (pc := 0xa1ba8) (w := 0xe400e000#32) (k := st1bBiKey) (by simp)
  exact ⟨⟨q,eq,floor,sel⟩, sve_stage_one_sat _ _ q eq sel (by decide +kernel)⟩

end IsaWitness.Chip.GB10
