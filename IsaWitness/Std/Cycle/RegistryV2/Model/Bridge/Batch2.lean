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

theorem aligned_2 : Aligned .«abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_3 : Aligned .«abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_4 : Aligned .«neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_5 : Aligned .«neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_10 : Aligned .«add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_11 : Aligned .«add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_12 : Aligned .«sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_13 : Aligned .«sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_27 : Aligned .«addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_28 : Aligned .«raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_29 : Aligned .«rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_30 : Aligned .«subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
