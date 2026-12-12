/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneSat
public import IsaWitness.Chip.GB10.SveLibcSelect

open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The inventory word at offset 0xa1ba0 has a mapped single-cycle witness.
The fetch address in that witness is independent of the inventory offset. -/
public theorem ld1b_bi_stage_one_safe :
    (∃ q : Query, q.word = 0xa400a020#32 ∧ q.floor = -1 ∧
      (decoder Empty).select q = some ld1bBiKey) ∧
    SveStageOneSat 0xa400a020#32 ld1bBiKey := by
  obtain ⟨q,eq,floor,sel,_⟩ := SveLibc.selected_at
    (pc := 0xa1ba0) (w := 0xa400a020#32) (k := ld1bBiKey) (by simp)
  exact ⟨⟨q,eq,floor,sel⟩, sve_stage_one_sat _ _ q eq sel (by decide +kernel)⟩

end IsaWitness.Chip.GB10
