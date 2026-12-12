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

theorem aligned_144 : Aligned .«cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_145 : Aligned .«cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_146 : Aligned .«cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_147 : Aligned .«cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_148 : Aligned .«cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_149 : Aligned .«cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_150 : Aligned .«cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_152 : Aligned .«cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_199 : Aligned .«dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_200 : Aligned .«dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_201 : Aligned .«dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_202 : Aligned .«eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
