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
theorem aligned_930 : Aligned .«sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd» :=
  refine_root _
    (refine_split 19
      (refine_split 20
        (refine_split 21
          (refine_split 22
            (refine_skip 0xbff8fc00#32 0x2f008400#32 (by decide) (by rfl) (by rfl))
            (refine_take dataProcFPSIMD_law (by rfl) (by rfl)))
          (refine_take dataProcFPSIMD_law (by rfl) (by rfl)))
        (refine_take dataProcFPSIMD_law (by rfl) (by rfl)))
      (refine_take dataProcFPSIMD_law (by rfl) (by rfl)))

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
