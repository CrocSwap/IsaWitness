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

theorem aligned_711 : Aligned .«pacia_aarch64_instrs_integer_pac_pacia_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_713 : Aligned .«pacib_aarch64_instrs_integer_pac_pacib_dp_1src» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_719 : Aligned .«rbit_int_aarch64_instrs_integer_arithmetic_rbit» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_736 : Aligned .«rev_aarch64_instrs_integer_arithmetic_rev» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_737 : Aligned .«rev16_int_aarch64_instrs_integer_arithmetic_rev» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_738 : Aligned .«rev32_int_aarch64_instrs_integer_arithmetic_rev» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_742 : Aligned .«rmif_aarch64_instrs_integer_flags_rmif» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_781 : Aligned .«sdiv_aarch64_instrs_integer_arithmetic_div» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_782 : Aligned .«udiv_aarch64_instrs_integer_arithmetic_div» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_791 : Aligned .«setf_aarch64_instrs_integer_flags_setf» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_828 : Aligned .«smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_829 : Aligned .«smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
