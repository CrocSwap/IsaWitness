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

theorem aligned_830 : Aligned .«umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_831 : Aligned .«umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_833 : Aligned .«smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_848 : Aligned .«smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_861 : Aligned .«smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_862 : Aligned .«umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_991 : Aligned .«subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_992 : Aligned .«subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_1019 : Aligned .«umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_1020 : Aligned .«umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_1032 : Aligned .«xpac_aarch64_instrs_integer_pac_strip_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
