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

theorem aligned_517 : Aligned .«st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_518 : Aligned .«st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_519 : Aligned .«st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_520 : Aligned .«st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_521 : Aligned .«st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_522 : Aligned .«st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_523 : Aligned .«st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_524 : Aligned .«ld64b_aarch64_instrs_memory_atomicops_ld_acc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_525 : Aligned .«ldadd_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_526 : Aligned .«ldaddb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_527 : Aligned .«ldaddh_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_528 : Aligned .«ldclr_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
