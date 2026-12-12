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

theorem aligned_196 : Aligned .«drps_aarch64_instrs_branch_unconditional_dret» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_197 : Aligned .«dsb_aarch64_instrs_system_barriers_dsb» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_198 : Aligned .«dsb_aarch64_instrs_system_barriers_dsb_nxs» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_203 : Aligned .«eret_aarch64_instrs_branch_unconditional_eret» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_204 : Aligned .«ereta_aarch64_instrs_branch_unconditional_eret» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_478 : Aligned .«hlt_aarch64_instrs_system_exceptions_debug_halt» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_479 : Aligned .«hvc_aarch64_instrs_system_exceptions_runtime_hvc» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_483 : Aligned .«isb_aarch64_instrs_system_barriers_isb» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_701 : Aligned .«mrs_aarch64_instrs_system_register_system» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_702 : Aligned .«msr_reg_aarch64_instrs_system_register_system» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_712 : Aligned .«pacia_aarch64_instrs_integer_pac_pacia_hint» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_714 : Aligned .«pacib_aarch64_instrs_integer_pac_pacib_hint» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
