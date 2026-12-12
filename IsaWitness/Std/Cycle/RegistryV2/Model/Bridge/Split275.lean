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
theorem aligned_275 : Aligned .«fcvt_float_aarch64_instrs_float_convert_fp» :=
  refine_root _
    (refine_split 15
      (refine_split 16
        (refine_take dataProcFPSIMD_law (by rfl) (by rfl))
        (refine_split 22
          (refine_take dataProcFPSIMD_law (by rfl) (by rfl))
          (refine_split 23
            (refine_skip 0xfffffc00#32 0x1e634000#32 (by decide) (by rfl) (by rfl))
            (refine_take dataProcFPSIMD_law (by rfl) (by rfl)))))
      (refine_take dataProcFPSIMD_law (by rfl) (by rfl)))

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
