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

theorem aligned_679 : Aligned .«stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_680 : Aligned .«ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_681 : Aligned .«ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_682 : Aligned .«ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_683 : Aligned .«ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_684 : Aligned .«ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_685 : Aligned .«ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_686 : Aligned .«prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_687 : Aligned .«stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_688 : Aligned .«sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_689 : Aligned .«sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_716 : Aligned .«prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
