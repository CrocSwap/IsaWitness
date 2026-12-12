/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Refinement
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.BranchExcSysLaw
import all IsaWitness.Std.Base.Inventory.Defs

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

namespace Bridge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem aligned_703 : Aligned .«msr_imm_aarch64_instrs_system_register_cpsr» :=
  refine_root _
    (refine_split 5
      (refine_split 6
        (refine_split 7
          (refine_split 8
            (refine_split 9
              (refine_split 10
                (refine_split 11
                  (refine_split 16
                    (refine_split 17
                      (refine_split 18
                        (refine_skip 0xffffffff#32 0xd500401f#32 (by decide) (by rfl) (by rfl))
                        (refine_take branchExcSys_law (by rfl) (by rfl)))
                      (refine_take branchExcSys_law (by rfl) (by rfl)))
                    (refine_take branchExcSys_law (by rfl) (by rfl)))
                  (refine_take branchExcSys_law (by rfl) (by rfl)))
                (refine_take branchExcSys_law (by rfl) (by rfl)))
              (refine_take branchExcSys_law (by rfl) (by rfl)))
            (refine_take branchExcSys_law (by rfl) (by rfl)))
          (refine_take branchExcSys_law (by rfl) (by rfl)))
        (refine_split 7
          (refine_split 8
            (refine_split 9
              (refine_split 10
                (refine_split 11
                  (refine_split 16
                    (refine_split 17
                      (refine_split 18
                        (refine_skip 0xffffffff#32 0xd500405f#32 (by decide) (by rfl) (by rfl))
                        (refine_take branchExcSys_law (by rfl) (by rfl)))
                      (refine_take branchExcSys_law (by rfl) (by rfl)))
                    (refine_take branchExcSys_law (by rfl) (by rfl)))
                  (refine_take branchExcSys_law (by rfl) (by rfl)))
                (refine_take branchExcSys_law (by rfl) (by rfl)))
              (refine_take branchExcSys_law (by rfl) (by rfl)))
            (refine_take branchExcSys_law (by rfl) (by rfl)))
          (refine_take branchExcSys_law (by rfl) (by rfl))))
      (refine_take branchExcSys_law (by rfl) (by rfl)))

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
