module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld2Lane.drawsSafe_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld4.drawsSafe_ok :
    Forms.SimdStructure.Ld4.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St1.drawsSafe_ok :
    Forms.SimdStructure.St1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld4Lane.drawsSafe_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St2.drawsSafe_ok :
    Forms.SimdStructure.St2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St2Lane.drawsSafe_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St3LanePost.drawsSafe_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St4.drawsSafe_ok :
    Forms.SimdStructure.St4.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld1.drawsSafe_ok :
    Forms.SimdStructure.Ld1.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld2MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld4MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld3Replicate.drawsSafe_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
