/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Certify
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcRegLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem aligned_185 : Aligned .«crc32_aarch64_instrs_integer_crc» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_186 : Aligned .«crc32c_aarch64_instrs_integer_crc» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_187 : Aligned .«csel_aarch64_instrs_integer_conditional_select» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_188 : Aligned .«csinc_aarch64_instrs_integer_conditional_select» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_189 : Aligned .«csinv_aarch64_instrs_integer_conditional_select» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_190 : Aligned .«csneg_aarch64_instrs_integer_conditional_select» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_191 : Aligned .«ctz_aarch64_instrs_integer_arithmetic_unary_ctz» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_690 : Aligned .«madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_691 : Aligned .«msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_708 : Aligned .«pacda_aarch64_instrs_integer_pac_pacda_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_709 : Aligned .«pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_710 : Aligned .«pacga_aarch64_instrs_integer_pac_pacga_dp_2src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
