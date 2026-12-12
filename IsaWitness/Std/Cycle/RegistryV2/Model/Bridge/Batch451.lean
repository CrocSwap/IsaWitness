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

theorem aligned_451 : Aligned .«frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_452 : Aligned .«frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_453 : Aligned .«frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_454 : Aligned .«frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_455 : Aligned .«frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_456 : Aligned .«frinta_float_aarch64_instrs_float_arithmetic_round_frint» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_457 : Aligned .«frinti_float_aarch64_instrs_float_arithmetic_round_frint» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_458 : Aligned .«frintm_float_aarch64_instrs_float_arithmetic_round_frint» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_459 : Aligned .«frintn_float_aarch64_instrs_float_arithmetic_round_frint» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_460 : Aligned .«frintp_float_aarch64_instrs_float_arithmetic_round_frint» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_461 : Aligned .«frintx_float_aarch64_instrs_float_arithmetic_round_frint» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_462 : Aligned .«frintz_float_aarch64_instrs_float_arithmetic_round_frint» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
