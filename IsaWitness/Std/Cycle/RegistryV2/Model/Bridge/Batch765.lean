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

theorem aligned_765 : Aligned .«ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_766 : Aligned .«uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_767 : Aligned .«usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_769 : Aligned .«scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_771 : Aligned .«ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_773 : Aligned .«scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_774 : Aligned .«scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_775 : Aligned .«scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_776 : Aligned .«scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_777 : Aligned .«ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_778 : Aligned .«ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_779 : Aligned .«ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
