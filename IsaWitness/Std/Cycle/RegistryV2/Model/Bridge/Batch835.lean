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

theorem aligned_835 : Aligned .«smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_836 : Aligned .«umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_837 : Aligned .«umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_838 : Aligned .«smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_839 : Aligned .«sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_840 : Aligned .«umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_841 : Aligned .«uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_842 : Aligned .«smaxv_advsimd_aarch64_instrs_vector_reduce_int_max» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_843 : Aligned .«sminv_advsimd_aarch64_instrs_vector_reduce_int_max» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_844 : Aligned .«umaxv_advsimd_aarch64_instrs_vector_reduce_int_max» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_845 : Aligned .«uminv_advsimd_aarch64_instrs_vector_reduce_int_max» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

theorem aligned_849 : Aligned .«smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum» :=
  certify dataProcFPSIMD_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
