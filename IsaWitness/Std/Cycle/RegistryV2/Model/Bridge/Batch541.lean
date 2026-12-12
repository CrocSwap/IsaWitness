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

theorem aligned_541 : Aligned .«ldsminb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_542 : Aligned .«ldsminh_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_543 : Aligned .«ldumax_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_544 : Aligned .«ldumaxb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_545 : Aligned .«ldumaxh_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_546 : Aligned .«ldumin_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_547 : Aligned .«lduminb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_548 : Aligned .«lduminh_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_551 : Aligned .«ldapr_aarch64_instrs_memory_ordered_rcpc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_552 : Aligned .«ldapr_aarch64_instrs_memory_ordered_rcpc_writeback» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_553 : Aligned .«ldaprb_aarch64_instrs_memory_ordered_rcpc» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_554 : Aligned .«ldaprh_aarch64_instrs_memory_ordered_rcpc» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
