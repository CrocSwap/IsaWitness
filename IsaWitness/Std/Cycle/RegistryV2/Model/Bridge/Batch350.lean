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

theorem aligned_350 : Aligned .«fmaxnm_float_aarch64_instrs_float_arithmetic_max_min» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_351 : Aligned .«fmin_float_aarch64_instrs_float_arithmetic_max_min» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_352 : Aligned .«fminnm_float_aarch64_instrs_float_arithmetic_max_min» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_405 : Aligned .«fmov_advsimd_aarch64_instrs_vector_fp16_movi» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_407 : Aligned .«fmov_float_imm_aarch64_instrs_float_move_fp_imm» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_410 : Aligned .«fmul_float_aarch64_instrs_float_arithmetic_mul_product» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_411 : Aligned .«fnmul_float_aarch64_instrs_float_arithmetic_mul_product» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_434 : Aligned .«frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_435 : Aligned .«frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_436 : Aligned .«frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_437 : Aligned .«frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_438 : Aligned .«frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
