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

theorem aligned_59 : Aligned .«rorv_aarch64_instrs_integer_shift_variable» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_60 : Aligned .«autda_aarch64_instrs_integer_pac_autda_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_61 : Aligned .«autdb_aarch64_instrs_integer_pac_autdb_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_62 : Aligned .«autia_aarch64_instrs_integer_pac_autia_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_64 : Aligned .«autib_aarch64_instrs_integer_pac_autib_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_119 : Aligned .«ccmn_reg_aarch64_instrs_integer_conditional_compare_register» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_120 : Aligned .«ccmp_reg_aarch64_instrs_integer_conditional_compare_register» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_121 : Aligned .«ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_122 : Aligned .«ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_127 : Aligned .«cls_int_aarch64_instrs_integer_arithmetic_cnt» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_128 : Aligned .«clz_int_aarch64_instrs_integer_arithmetic_cnt» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_151 : Aligned .«cnt_aarch64_instrs_integer_arithmetic_unary_cnt» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
