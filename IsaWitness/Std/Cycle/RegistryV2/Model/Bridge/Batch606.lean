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

theorem aligned_606 : Aligned .«stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_607 : Aligned .«stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_608 : Aligned .«stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_609 : Aligned .«ldp_gen_aarch64_instrs_memory_pair_general_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_610 : Aligned .«ldp_gen_aarch64_instrs_memory_pair_general_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_611 : Aligned .«ldp_gen_aarch64_instrs_memory_pair_general_offset» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_612 : Aligned .«ldpsw_aarch64_instrs_memory_pair_general_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_613 : Aligned .«ldpsw_aarch64_instrs_memory_pair_general_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_614 : Aligned .«ldpsw_aarch64_instrs_memory_pair_general_offset» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_615 : Aligned .«stp_gen_aarch64_instrs_memory_pair_general_post_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_616 : Aligned .«stp_gen_aarch64_instrs_memory_pair_general_pre_idx» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_617 : Aligned .«stp_gen_aarch64_instrs_memory_pair_general_offset» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
