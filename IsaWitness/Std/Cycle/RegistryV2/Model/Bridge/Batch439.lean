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

theorem aligned_439 : Aligned .«frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_440 : Aligned .«frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_441 : Aligned .«frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_442 : Aligned .«frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_443 : Aligned .«frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_444 : Aligned .«frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_445 : Aligned .«frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_446 : Aligned .«frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_447 : Aligned .«frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_448 : Aligned .«frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_449 : Aligned .«frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_450 : Aligned .«frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
