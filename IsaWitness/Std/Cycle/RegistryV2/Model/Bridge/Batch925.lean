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

theorem aligned_925 : Aligned .«uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_927 : Aligned .«sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_928 : Aligned .«sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_929 : Aligned .«sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_931 : Aligned .«sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_933 : Aligned .«sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_935 : Aligned .«uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_937 : Aligned .«sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_938 : Aligned .«sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_939 : Aligned .«uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_940 : Aligned .«uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_941 : Aligned .«sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
