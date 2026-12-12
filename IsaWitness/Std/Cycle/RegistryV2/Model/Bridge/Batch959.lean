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

theorem aligned_959 : Aligned .«urshr_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_961 : Aligned .«ursra_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_963 : Aligned .«ushr_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_965 : Aligned .«usra_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_993 : Aligned .«sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_994 : Aligned .«usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_995 : Aligned .«suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_996 : Aligned .«suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_997 : Aligned .«usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_998 : Aligned .«usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1007 : Aligned .«tbl_advsimd_aarch64_instrs_vector_transfer_vector_table» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1008 : Aligned .«tbx_advsimd_aarch64_instrs_vector_transfer_vector_table» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
