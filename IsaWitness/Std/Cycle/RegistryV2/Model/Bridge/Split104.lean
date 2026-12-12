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
theorem aligned_104 : Aligned .«hint_aarch64_instrs_system_hints» :=
  refine_root _
    (refine_split 6
      (refine_split 7
        (refine_split 5
          (refine_split 8
            (refine_split 9
              (refine_split 10
                (refine_take branchExcSys_law (by rfl) (by rfl))
                (refine_split 11
                  (refine_skip 0xffffff3f#32 0xd503241f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl))))
              (refine_split 10
                (refine_split 11
                  (refine_skip 0xffffffff#32 0xd503221f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl)))
                (refine_take branchExcSys_law (by rfl) (by rfl))))
            (refine_split 9
              (refine_split 10
                (refine_take branchExcSys_law (by rfl) (by rfl))
                (refine_split 11
                  (refine_skip 0xffffffff#32 0xd503251f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl))))
              (refine_take branchExcSys_law (by rfl) (by rfl))))
          (refine_take branchExcSys_law (by rfl) (by rfl)))
        (refine_split 8
          (refine_split 5
            (refine_split 9
              (refine_split 10
                (refine_take branchExcSys_law (by rfl) (by rfl))
                (refine_split 11
                  (refine_skip 0xffffff3f#32 0xd503241f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl))))
              (refine_split 10
                (refine_split 11
                  (refine_skip 0xffffffff#32 0xd503229f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl)))
                (refine_take branchExcSys_law (by rfl) (by rfl))))
            (refine_take branchExcSys_law (by rfl) (by rfl)))
          (refine_split 10
            (refine_split 11
              (refine_skip 0xfffffddf#32 0xd503219f#32 (by decide) (by rfl) (by rfl))
              (refine_take branchExcSys_law (by rfl) (by rfl)))
            (refine_take branchExcSys_law (by rfl) (by rfl)))))
      (refine_split 7
        (refine_split 5
          (refine_split 8
            (refine_split 9
              (refine_split 10
                (refine_take branchExcSys_law (by rfl) (by rfl))
                (refine_split 11
                  (refine_skip 0xffffff3f#32 0xd503241f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl))))
              (refine_take branchExcSys_law (by rfl) (by rfl)))
            (refine_take branchExcSys_law (by rfl) (by rfl)))
          (refine_split 8
            (refine_split 9
              (refine_take branchExcSys_law (by rfl) (by rfl))
              (refine_split 10
                (refine_split 11
                  (refine_skip 0xffffffff#32 0xd503227f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl)))
                (refine_take branchExcSys_law (by rfl) (by rfl))))
            (refine_take branchExcSys_law (by rfl) (by rfl))))
        (refine_split 8
          (refine_split 5
            (refine_split 9
              (refine_split 10
                (refine_split 11
                  (refine_skip 0xffffffff#32 0xd50320df#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl)))
                (refine_split 11
                  (refine_skip 0xffffff3f#32 0xd503241f#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl))))
              (refine_split 10
                (refine_split 11
                  (refine_skip 0xffffffff#32 0xd50322df#32 (by decide) (by rfl) (by rfl))
                  (refine_take branchExcSys_law (by rfl) (by rfl)))
                (refine_take branchExcSys_law (by rfl) (by rfl))))
            (refine_take branchExcSys_law (by rfl) (by rfl)))
          (refine_split 10
            (refine_split 11
              (refine_skip 0xfffffddf#32 0xd50321df#32 (by decide) (by rfl) (by rfl))
              (refine_take branchExcSys_law (by rfl) (by rfl)))
            (refine_take branchExcSys_law (by rfl) (by rfl))))))

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
