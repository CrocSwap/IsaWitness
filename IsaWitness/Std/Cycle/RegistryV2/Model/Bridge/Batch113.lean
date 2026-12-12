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

theorem aligned_113 : Aligned .«cas_aarch64_instrs_memory_atomicops_cas_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_114 : Aligned .«casb_aarch64_instrs_memory_atomicops_cas_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_115 : Aligned .«cash_aarch64_instrs_memory_atomicops_cas_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_484 : Aligned .«ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_485 : Aligned .«ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_486 : Aligned .«ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_487 : Aligned .«ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_488 : Aligned .«ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_489 : Aligned .«ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_490 : Aligned .«ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_491 : Aligned .«ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_492 : Aligned .«ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
