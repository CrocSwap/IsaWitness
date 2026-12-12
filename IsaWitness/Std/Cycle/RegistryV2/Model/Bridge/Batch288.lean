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

theorem aligned_288 : Aligned .«fcvtns_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_289 : Aligned .«fcvtnu_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_290 : Aligned .«fcvtps_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_291 : Aligned .«fcvtpu_float_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_292 : Aligned .«fcvtzs_float_int_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_293 : Aligned .«fcvtzu_float_int_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_294 : Aligned .«fjcvtzs_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_295 : Aligned .«fmov_float_gen_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_296 : Aligned .«scvtf_float_int_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_297 : Aligned .«ucvtf_float_int_aarch64_instrs_float_convert_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_298 : Aligned .«fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_299 : Aligned .«fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
