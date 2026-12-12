/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Certify
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem aligned_888 : Aligned .«sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_889 : Aligned .«sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_890 : Aligned .«sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_891 : Aligned .«sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_892 : Aligned .«sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_893 : Aligned .«sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_894 : Aligned .«sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_895 : Aligned .«sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_896 : Aligned .«sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_897 : Aligned .«sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_898 : Aligned .«sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_899 : Aligned .«sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
