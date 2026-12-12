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

theorem aligned_912 : Aligned .«uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_913 : Aligned .«uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_914 : Aligned .«uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_915 : Aligned .«urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_916 : Aligned .«urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_917 : Aligned .«ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_918 : Aligned .«ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_919 : Aligned .«sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_920 : Aligned .«sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_921 : Aligned .«sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_923 : Aligned .«uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_924 : Aligned .«uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
