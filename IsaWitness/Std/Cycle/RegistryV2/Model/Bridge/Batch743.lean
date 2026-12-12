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

theorem aligned_743 : Aligned .«rprfm_reg_aarch64_instrs_memory_single_general_range» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_972 : Aligned .«st64b_aarch64_instrs_memory_atomicops_st_acc_st64b» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_973 : Aligned .«st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_974 : Aligned .«st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_1000 : Aligned .«swp_aarch64_instrs_memory_atomicops_swp» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_1001 : Aligned .«swpb_aarch64_instrs_memory_atomicops_swp» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_1002 : Aligned .«swph_aarch64_instrs_memory_atomicops_swp» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_1003 : Aligned .«swpp_aarch64_instrs_memory_atomicops_swp_128» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
