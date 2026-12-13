module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Draws.Table

/-! Draw-safety facts (`drawsSafe_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_draws.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St4LanePost.drawsSafe_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St1Lane.drawsSafe_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St2MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St1MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St3.drawsSafe_ok :
    Forms.SimdStructure.St3.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.drawsSafe_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.drawsSafe_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld2LanePost.drawsSafe_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld3Lane.drawsSafe_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld3MultiplePost.drawsSafe_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.Ld2.drawsSafe_ok :
    Forms.SimdStructure.Ld2.data.AllProgs (·.DrawsSafe) := by
  ds_walk

theorem Forms.SimdStructure.St3Lane.drawsSafe_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs (·.DrawsSafe) := by
  ds_walk

end
end IsaWitness.Forms.Impl
