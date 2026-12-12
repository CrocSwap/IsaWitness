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

theorem aligned_864 : Aligned .«umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_865 : Aligned .«smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_866 : Aligned .«umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_867 : Aligned .«sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_868 : Aligned .«sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_869 : Aligned .«sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_870 : Aligned .«sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_871 : Aligned .«sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_872 : Aligned .«sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_873 : Aligned .«uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_874 : Aligned .«uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_875 : Aligned .«sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
