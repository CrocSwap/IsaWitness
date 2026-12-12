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

theorem aligned_132 : Aligned .«cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_133 : Aligned .«cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_134 : Aligned .«cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_135 : Aligned .«cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_136 : Aligned .«cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_137 : Aligned .«cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_138 : Aligned .«cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_139 : Aligned .«cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_140 : Aligned .«cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_141 : Aligned .«cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_142 : Aligned .«cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_143 : Aligned .«cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
