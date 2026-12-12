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

theorem aligned_25 : Aligned .«subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_48 : Aligned .«and_log_shift_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_49 : Aligned .«ands_log_shift_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_50 : Aligned .«bic_log_shift_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_51 : Aligned .«bics_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_52 : Aligned .«eon_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_53 : Aligned .«eor_log_shift_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_54 : Aligned .«orn_log_shift_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_55 : Aligned .«orr_log_shift_aarch64_instrs_integer_logical_shiftedreg» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_56 : Aligned .«asrv_aarch64_instrs_integer_shift_variable» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_57 : Aligned .«lslv_aarch64_instrs_integer_shift_variable» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

theorem aligned_58 : Aligned .«lsrv_aarch64_instrs_integer_shift_variable» :=
  certify dataProcReg_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
