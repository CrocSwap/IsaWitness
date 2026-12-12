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

theorem aligned_718 : Aligned .«rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_739 : Aligned .«rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_740 : Aligned .«rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_741 : Aligned .«rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_744 : Aligned .«rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_746 : Aligned .«saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_747 : Aligned .«sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_748 : Aligned .«uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_749 : Aligned .«uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_750 : Aligned .«sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_751 : Aligned .«sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_752 : Aligned .«uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
