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

theorem aligned_753 : Aligned .«uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_754 : Aligned .«sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_755 : Aligned .«saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_756 : Aligned .«uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_757 : Aligned .«uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_758 : Aligned .«saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_759 : Aligned .«ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_760 : Aligned .«uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_761 : Aligned .«usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_762 : Aligned .«saddlv_advsimd_aarch64_instrs_vector_reduce_add_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_763 : Aligned .«uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_764 : Aligned .«saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
