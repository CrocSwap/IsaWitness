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

theorem aligned_780 : Aligned .«ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_783 : Aligned .«sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_784 : Aligned .«udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_785 : Aligned .«sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_786 : Aligned .«udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_796 : Aligned .«sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_797 : Aligned .«sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_798 : Aligned .«sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_799 : Aligned .«sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_800 : Aligned .«sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_801 : Aligned .«sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_802 : Aligned .«sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
