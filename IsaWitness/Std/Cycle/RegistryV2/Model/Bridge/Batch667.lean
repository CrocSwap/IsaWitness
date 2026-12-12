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

theorem aligned_667 : Aligned .«ldra_aarch64_instrs_memory_single_general_immediate_signed_pac» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_668 : Aligned .«ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_669 : Aligned .«ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_670 : Aligned .«ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_671 : Aligned .«ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_672 : Aligned .«ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_673 : Aligned .«ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_674 : Aligned .«ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_675 : Aligned .«sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_676 : Aligned .«sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_677 : Aligned .«sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_678 : Aligned .«ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
