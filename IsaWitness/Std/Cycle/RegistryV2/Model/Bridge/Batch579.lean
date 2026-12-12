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

theorem aligned_579 : Aligned .«ldaxp_aarch64_instrs_memory_exclusive_pair» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_580 : Aligned .«ldxp_aarch64_instrs_memory_exclusive_pair» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_581 : Aligned .«stlxp_aarch64_instrs_memory_exclusive_pair» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_582 : Aligned .«stxp_aarch64_instrs_memory_exclusive_pair» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_583 : Aligned .«ldaxr_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_584 : Aligned .«ldaxrb_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_585 : Aligned .«ldaxrh_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_586 : Aligned .«ldxr_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_587 : Aligned .«ldxrb_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_588 : Aligned .«ldxrh_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_589 : Aligned .«stlxr_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_590 : Aligned .«stlxrb_aarch64_instrs_memory_exclusive_single» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
