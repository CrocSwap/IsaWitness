/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Certify
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.LoadStoreLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem aligned_654 : Aligned .«strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_655 : Aligned .«ldr_reg_gen_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_656 : Aligned .«ldrb_reg_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_657 : Aligned .«ldrh_reg_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_658 : Aligned .«ldrsb_reg_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_659 : Aligned .«ldrsh_reg_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_660 : Aligned .«ldrsw_reg_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_662 : Aligned .«str_reg_gen_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_663 : Aligned .«strb_reg_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_664 : Aligned .«strh_reg_aarch64_instrs_memory_single_general_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_665 : Aligned .«ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_666 : Aligned .«str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
