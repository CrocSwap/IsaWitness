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

theorem aligned_900 : Aligned .«sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_901 : Aligned .«sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_902 : Aligned .«sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_903 : Aligned .«sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_904 : Aligned .«sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_905 : Aligned .«sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_906 : Aligned .«sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_907 : Aligned .«srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_908 : Aligned .«srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_909 : Aligned .«sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_910 : Aligned .«sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_911 : Aligned .«uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
