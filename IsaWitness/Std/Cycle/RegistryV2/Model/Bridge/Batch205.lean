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

theorem aligned_205 : Aligned .«ext_advsimd_aarch64_instrs_vector_transfer_vector_extract» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_211 : Aligned .«fabs_float_aarch64_instrs_float_arithmetic_unary» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_212 : Aligned .«fmov_float_aarch64_instrs_float_arithmetic_unary» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_213 : Aligned .«fneg_float_aarch64_instrs_float_arithmetic_unary» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_214 : Aligned .«fsqrt_float_aarch64_instrs_float_arithmetic_unary» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_243 : Aligned .«fadd_float_aarch64_instrs_float_arithmetic_add_sub» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_244 : Aligned .«fsub_float_aarch64_instrs_float_arithmetic_add_sub» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_248 : Aligned .«fccmp_float_aarch64_instrs_float_compare_cond» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_249 : Aligned .«fccmpe_float_aarch64_instrs_float_compare_cond» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_272 : Aligned .«fcmp_float_aarch64_instrs_float_compare_uncond» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_273 : Aligned .«fcmpe_float_aarch64_instrs_float_compare_uncond» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_274 : Aligned .«fcsel_float_aarch64_instrs_float_move_fp_select» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
