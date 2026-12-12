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

theorem aligned_816 : Aligned .«uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_817 : Aligned .«sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_819 : Aligned .«sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_820 : Aligned .«sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_821 : Aligned .«sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_822 : Aligned .«sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_823 : Aligned .«sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_824 : Aligned .«sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_825 : Aligned .«sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_826 : Aligned .«sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_827 : Aligned .«sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_834 : Aligned .«smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
