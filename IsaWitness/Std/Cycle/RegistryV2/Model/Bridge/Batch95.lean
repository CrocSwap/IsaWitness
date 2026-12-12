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

theorem aligned_95 : Aligned .«reta_aarch64_instrs_branch_unconditional_register» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_96 : Aligned .«brk_aarch64_instrs_system_exceptions_debug_breakpoint» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_97 : Aligned .«bti_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_98 : Aligned .«chkfeat_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_99 : Aligned .«clrbhb_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_100 : Aligned .«csdb_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_101 : Aligned .«dgh_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_102 : Aligned .«esb_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_103 : Aligned .«gcsb_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_105 : Aligned .«nop_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_106 : Aligned .«psb_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_107 : Aligned .«sev_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
