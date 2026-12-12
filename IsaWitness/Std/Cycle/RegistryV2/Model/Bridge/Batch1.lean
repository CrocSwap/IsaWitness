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

theorem aligned_1 : Aligned .«abs_aarch64_instrs_integer_arithmetic_unary_abs» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_6 : Aligned .«adc_aarch64_instrs_integer_arithmetic_add_sub_carry» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_7 : Aligned .«adcs_aarch64_instrs_integer_arithmetic_add_sub_carry» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_8 : Aligned .«sbc_aarch64_instrs_integer_arithmetic_add_sub_carry» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_9 : Aligned .«sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_14 : Aligned .«add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_15 : Aligned .«adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_16 : Aligned .«sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_17 : Aligned .«subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_22 : Aligned .«add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_23 : Aligned .«adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_24 : Aligned .«sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
