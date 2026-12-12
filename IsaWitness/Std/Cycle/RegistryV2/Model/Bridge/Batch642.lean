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

theorem aligned_642 : Aligned .«ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_643 : Aligned .«ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_644 : Aligned .«ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_645 : Aligned .«ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_646 : Aligned .«str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_647 : Aligned .«str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_648 : Aligned .«str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_649 : Aligned .«strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_650 : Aligned .«strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_651 : Aligned .«strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_652 : Aligned .«strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_653 : Aligned .«strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
