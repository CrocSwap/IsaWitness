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

theorem aligned_31 : Aligned .«addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_32 : Aligned .«addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_33 : Aligned .«addv_advsimd_aarch64_instrs_vector_reduce_add_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_36 : Aligned .«aesd_advsimd_aarch64_instrs_vector_crypto_aes_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_37 : Aligned .«aese_advsimd_aarch64_instrs_vector_crypto_aes_round» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_38 : Aligned .«aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_39 : Aligned .«aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_44 : Aligned .«and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_45 : Aligned .«bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_46 : Aligned .«orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_47 : Aligned .«orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_71 : Aligned .«bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
