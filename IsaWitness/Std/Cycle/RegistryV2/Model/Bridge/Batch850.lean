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

theorem aligned_850 : Aligned .«smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_851 : Aligned .«umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_852 : Aligned .«umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_853 : Aligned .«smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_854 : Aligned .«smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_855 : Aligned .«umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_856 : Aligned .«umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_857 : Aligned .«smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_858 : Aligned .«ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_859 : Aligned .«usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_860 : Aligned .«smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_863 : Aligned .«smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
