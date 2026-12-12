/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Certify
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.BranchExcSysLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem aligned_768 : Aligned .«sb_aarch64_instrs_system_barriers_sb» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_846 : Aligned .«smc_aarch64_instrs_system_exceptions_runtime_smc» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_999 : Aligned .«svc_aarch64_instrs_system_exceptions_runtime_svc» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1004 : Aligned .«sys_aarch64_instrs_system_sysops» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1005 : Aligned .«sysl_aarch64_instrs_system_sysops» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1006 : Aligned .«sysp_aarch64_instrs_system_sysops_128» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1009 : Aligned .«tbnz_aarch64_instrs_branch_conditional_test» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1010 : Aligned .«tbz_aarch64_instrs_branch_conditional_test» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1028 : Aligned .«wfet_aarch64_instrs_system_sysinstwithreg_wfet» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1029 : Aligned .«wfit_aarch64_instrs_system_sysinstwithreg_wfit» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1030 : Aligned .«xaflag_aarch64_instrs_integer_flags_xaflag» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_1033 : Aligned .«xpac_aarch64_instrs_integer_pac_strip_hint» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
