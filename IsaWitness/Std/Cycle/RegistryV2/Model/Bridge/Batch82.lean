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

theorem aligned_82 : Aligned .«bic_advsimd_imm_aarch64_instrs_vector_logical» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_84 : Aligned .«mvni_advsimd_aarch64_instrs_vector_logical» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_85 : Aligned .«orr_advsimd_imm_aarch64_instrs_vector_logical» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_86 : Aligned .«bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_87 : Aligned .«bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_88 : Aligned .«bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_89 : Aligned .«eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_125 : Aligned .«cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_126 : Aligned .«clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_129 : Aligned .«cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_130 : Aligned .«cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_131 : Aligned .«cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
