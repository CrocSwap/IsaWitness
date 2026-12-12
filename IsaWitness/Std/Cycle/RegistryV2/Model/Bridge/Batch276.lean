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

theorem aligned_276 : Aligned .«fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_277 : Aligned .«fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_278 : Aligned .«fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_279 : Aligned .«fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_280 : Aligned .«fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_281 : Aligned .«fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_282 : Aligned .«fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_283 : Aligned .«fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_284 : Aligned .«fcvtas_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_285 : Aligned .«fcvtau_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_286 : Aligned .«fcvtms_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_287 : Aligned .«fcvtmu_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
