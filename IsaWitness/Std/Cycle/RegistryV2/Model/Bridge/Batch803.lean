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

theorem aligned_803 : Aligned .«sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_804 : Aligned .«sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_805 : Aligned .«sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_806 : Aligned .«sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_807 : Aligned .«sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_808 : Aligned .«sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_809 : Aligned .«sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_810 : Aligned .«shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_811 : Aligned .«uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_812 : Aligned .«shl_advsimd_aarch64_instrs_vector_shift_left_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_814 : Aligned .«shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_815 : Aligned .«shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
