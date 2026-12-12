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

theorem aligned_505 : Aligned .«st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_506 : Aligned .«st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_507 : Aligned .«st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_508 : Aligned .«ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_509 : Aligned .«ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_510 : Aligned .«ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_511 : Aligned .«ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_512 : Aligned .«ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_513 : Aligned .«ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_514 : Aligned .«ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_515 : Aligned .«ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_516 : Aligned .«st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
