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

theorem aligned_336 : Aligned .«scvtf_float_fix_aarch64_instrs_float_convert_fix» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_337 : Aligned .«ucvtf_float_fix_aarch64_instrs_float_convert_fix» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_338 : Aligned .«fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_339 : Aligned .«fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_340 : Aligned .«fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_341 : Aligned .«fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_344 : Aligned .«fdiv_float_aarch64_instrs_float_arithmetic_div» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_345 : Aligned .«fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_346 : Aligned .«fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_347 : Aligned .«fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_348 : Aligned .«fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_349 : Aligned .«fmax_float_aarch64_instrs_float_arithmetic_max_min» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
