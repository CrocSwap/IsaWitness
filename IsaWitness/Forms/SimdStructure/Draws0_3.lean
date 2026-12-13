module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld1LanePost.drawsSafe_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld3.drawsSafe_ok :
    Forms.SimdStructure.Ld3.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld1MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld3LanePost.drawsSafe_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
