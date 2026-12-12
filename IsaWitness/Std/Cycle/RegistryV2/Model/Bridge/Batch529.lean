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

theorem aligned_529 : Aligned .«ldclrb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_530 : Aligned .«ldclrh_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_531 : Aligned .«ldeor_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_532 : Aligned .«ldeorb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_533 : Aligned .«ldeorh_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_534 : Aligned .«ldset_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_535 : Aligned .«ldsetb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_536 : Aligned .«ldseth_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_537 : Aligned .«ldsmax_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_538 : Aligned .«ldsmaxb_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_539 : Aligned .«ldsmaxh_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_540 : Aligned .«ldsmin_aarch64_instrs_memory_atomicops_ld» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
