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

theorem aligned_1013 : Aligned .«trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1014 : Aligned .«trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1022 : Aligned .«umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1023 : Aligned .«urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1024 : Aligned .«ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1025 : Aligned .«usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1026 : Aligned .«uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1027 : Aligned .«uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1031 : Aligned .«xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1034 : Aligned .«xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_1035 : Aligned .«zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
