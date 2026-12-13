module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St2LanePost.drawsSafe_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.drawsSafe_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld1Replicate.drawsSafe_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld1Lane.drawsSafe_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld2Replicate.drawsSafe_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld4LanePost.drawsSafe_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.drawsSafe_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld4Replicate.drawsSafe_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St4Lane.drawsSafe_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St3MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St1LanePost.drawsSafe_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St4MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
