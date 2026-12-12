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

theorem aligned_555 : Aligned .«ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_556 : Aligned .«ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_557 : Aligned .«ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_558 : Aligned .«ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_559 : Aligned .«ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_560 : Aligned .«ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_561 : Aligned .«stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_562 : Aligned .«stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_563 : Aligned .«stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_564 : Aligned .«ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_565 : Aligned .«stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_566 : Aligned .«ldar_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
