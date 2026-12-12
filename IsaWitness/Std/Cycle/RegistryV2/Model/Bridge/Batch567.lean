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

theorem aligned_567 : Aligned .«ldarb_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_568 : Aligned .«ldarh_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_569 : Aligned .«ldlar_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_570 : Aligned .«ldlarb_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_571 : Aligned .«ldlarh_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_572 : Aligned .«stllr_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_573 : Aligned .«stllrb_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_574 : Aligned .«stllrh_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_575 : Aligned .«stlr_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_576 : Aligned .«stlr_aarch64_instrs_memory_ordered_writeback» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_577 : Aligned .«stlrb_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

theorem aligned_578 : Aligned .«stlrh_aarch64_instrs_memory_ordered» :=
  certify loadStore_law _ (by rfl) (by rfl)

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
