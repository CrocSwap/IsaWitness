/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Refinement
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.DataProcFPSIMDLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem aligned_83 : Aligned .«movi_advsimd_aarch64_instrs_vector_logical» :=
  refine_root _
    (refine_split 12
      (refine_take dataProcFPSIMD_law (by rfl) (by rfl))
      (refine_split 29
        (refine_take dataProcFPSIMD_law (by rfl) (by rfl))
        (refine_skip 0xbff81c00#32 0x2f001400#32 (by decide) (by rfl) (by rfl))))

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
