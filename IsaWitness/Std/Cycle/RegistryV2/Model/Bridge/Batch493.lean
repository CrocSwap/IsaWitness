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

theorem aligned_493 : Aligned .«ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_494 : Aligned .«ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_495 : Aligned .«ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_496 : Aligned .«ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_497 : Aligned .«ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_498 : Aligned .«ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_499 : Aligned .«ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_500 : Aligned .«st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_501 : Aligned .«st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_502 : Aligned .«st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_503 : Aligned .«st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_504 : Aligned .«st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
