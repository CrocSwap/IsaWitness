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

theorem aligned_63 : Aligned .«autia_aarch64_instrs_integer_pac_autia_hint» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_65 : Aligned .«autib_aarch64_instrs_integer_pac_autib_hint» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_66 : Aligned .«axflag_aarch64_instrs_integer_flags_axflag» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_67 : Aligned .«b_uncond_aarch64_instrs_branch_unconditional_immediate» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_68 : Aligned .«bl_aarch64_instrs_branch_unconditional_immediate» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_69 : Aligned .«b_cond_aarch64_instrs_branch_conditional_cond» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_70 : Aligned .«bc_cond_aarch64_instrs_branch_conditional_hinted» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_90 : Aligned .«blr_aarch64_instrs_branch_unconditional_register» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_91 : Aligned .«blra_aarch64_instrs_branch_unconditional_register» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_92 : Aligned .«br_aarch64_instrs_branch_unconditional_register» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_93 : Aligned .«bra_aarch64_instrs_branch_unconditional_register» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

theorem aligned_94 : Aligned .«ret_aarch64_instrs_branch_unconditional_register» :=
  certify branchExcSys_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
