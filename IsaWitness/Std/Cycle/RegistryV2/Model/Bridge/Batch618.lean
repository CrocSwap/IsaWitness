/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Certify
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.LoadStoreLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem aligned_618 : Aligned .«ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_619 : Aligned .«ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_620 : Aligned .«ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_621 : Aligned .«str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_622 : Aligned .«str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_623 : Aligned .«str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_624 : Aligned .«ldr_lit_gen_aarch64_instrs_memory_literal_general» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_625 : Aligned .«ldrsw_lit_aarch64_instrs_memory_literal_general» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_626 : Aligned .«prfm_lit_aarch64_instrs_memory_literal_general» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_627 : Aligned .«ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_628 : Aligned .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_629 : Aligned .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
