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

theorem aligned_630 : Aligned .«ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_631 : Aligned .«ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_632 : Aligned .«ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_633 : Aligned .«ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_634 : Aligned .«ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_635 : Aligned .«ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_636 : Aligned .«ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_637 : Aligned .«ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_638 : Aligned .«ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_639 : Aligned .«ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_640 : Aligned .«ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_641 : Aligned .«ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
