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

theorem aligned_591 : Aligned .«stlxrh_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_592 : Aligned .«stxr_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_593 : Aligned .«stxrb_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_594 : Aligned .«stxrh_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_595 : Aligned .«ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_599 : Aligned .«ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_600 : Aligned .«stnp_gen_aarch64_instrs_memory_pair_general_no_alloc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_601 : Aligned .«ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_602 : Aligned .«stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_603 : Aligned .«ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_604 : Aligned .«ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_605 : Aligned .«ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
