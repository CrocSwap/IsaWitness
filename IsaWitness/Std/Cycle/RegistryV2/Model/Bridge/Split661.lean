/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Refinement
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.LoadStoreLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem aligned_661 : Aligned .«prfm_reg_aarch64_instrs_memory_single_general_register» :=
  refine_root _
    (refine_split 3
      (refine_take loadStore_law (by rfl) (by rfl))
      (refine_split 4
        (refine_take loadStore_law (by rfl) (by rfl))
        (refine_skip 0xffe04c18#32 0xf8a04818#32 (by decide) (by rfl) (by rfl))))

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
