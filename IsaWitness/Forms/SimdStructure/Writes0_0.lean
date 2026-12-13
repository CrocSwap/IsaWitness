module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.St4LanePost.writes_ok :
    Forms.SimdStructure.St4LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St4LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1Lane.writes_ok :
    Forms.SimdStructure.St1Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St1Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St2MultiplePost.writes_ok :
    Forms.SimdStructure.St2MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St2MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1MultiplePost.writes_ok :
    Forms.SimdStructure.St1MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St1MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3.writes_ok :
    Forms.SimdStructure.St3.data.AllProgs (·.Writes Forms.SimdStructure.St3.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld4ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2ReplicatePost.writes_ok :
    Forms.SimdStructure.Ld2ReplicatePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2ReplicatePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2LanePost.writes_ok :
    Forms.SimdStructure.Ld2LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3Lane.writes_ok :
    Forms.SimdStructure.Ld3Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3MultiplePost.writes_ok :
    Forms.SimdStructure.Ld3MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2.writes_ok :
    Forms.SimdStructure.Ld2.data.AllProgs (·.Writes Forms.SimdStructure.Ld2.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3Lane.writes_ok :
    Forms.SimdStructure.St3Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St3Lane.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
