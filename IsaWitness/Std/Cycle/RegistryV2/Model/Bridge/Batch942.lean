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

theorem aligned_942 : Aligned .«sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_943 : Aligned .«uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_944 : Aligned .«uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_945 : Aligned .«sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_946 : Aligned .«sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_947 : Aligned .«srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_948 : Aligned .«urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_949 : Aligned .«sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_951 : Aligned .«srshr_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_953 : Aligned .«srsra_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_955 : Aligned .«sshr_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_957 : Aligned .«ssra_advsimd_aarch64_instrs_vector_shift_right_sisd» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
