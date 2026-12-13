module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St2LanePost.writes_ok :
    Forms.SimdStructure.St2LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St2LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld1ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1Replicate.writes_ok :
    Forms.SimdStructure.Ld1Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1Replicate.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1Lane.writes_ok :
    Forms.SimdStructure.Ld1Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2Replicate.writes_ok :
    Forms.SimdStructure.Ld2Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2Replicate.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4LanePost.writes_ok :
    Forms.SimdStructure.Ld4LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld3ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4Replicate.writes_ok :
    Forms.SimdStructure.Ld4Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4Replicate.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St4Lane.writes_ok :
    Forms.SimdStructure.St4Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St4Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3MultiplePost.writes_ok :
    Forms.SimdStructure.St3MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St3MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1LanePost.writes_ok :
    Forms.SimdStructure.St1LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St1LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St4MultiplePost.writes_ok :
    Forms.SimdStructure.St4MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St4MultiplePost.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
