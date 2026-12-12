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

theorem aligned_324 : Aligned .«fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_325 : Aligned .«fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_326 : Aligned .«fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_327 : Aligned .«fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_328 : Aligned .«fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_329 : Aligned .«fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_330 : Aligned .«fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_331 : Aligned .«fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_332 : Aligned .«fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_333 : Aligned .«fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_334 : Aligned .«fcvtzs_float_fix_aarch64_instrs_float_convert_fix» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_335 : Aligned .«fcvtzu_float_fix_aarch64_instrs_float_convert_fix» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
