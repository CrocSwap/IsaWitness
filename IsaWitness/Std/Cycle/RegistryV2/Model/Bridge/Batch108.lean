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

theorem aligned_108 : Aligned .«sevl_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_109 : Aligned .«tsb_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_110 : Aligned .«wfe_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_111 : Aligned .«wfi_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_112 : Aligned .«yield_aarch64_instrs_system_hints» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_117 : Aligned .«cbnz_aarch64_instrs_branch_conditional_compare» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_118 : Aligned .«cbz_aarch64_instrs_branch_conditional_compare» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_123 : Aligned .«cfinv_aarch64_instrs_integer_flags_cfinv» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_192 : Aligned .«dcps1_aarch64_instrs_system_exceptions_debug_exception» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_193 : Aligned .«dcps2_aarch64_instrs_system_exceptions_debug_exception» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_194 : Aligned .«dcps3_aarch64_instrs_system_exceptions_debug_exception» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_195 : Aligned .«dmb_aarch64_instrs_system_barriers_dmb» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
