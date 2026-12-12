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

theorem aligned_480 : Aligned .«ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_481 : Aligned .«ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_692 : Aligned .«mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_693 : Aligned .«mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_694 : Aligned .«mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_695 : Aligned .«mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_704 : Aligned .«mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_705 : Aligned .«pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_706 : Aligned .«mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_707 : Aligned .«not_advsimd_aarch64_instrs_vector_arithmetic_unary_not» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_715 : Aligned .«pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_717 : Aligned .«rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
