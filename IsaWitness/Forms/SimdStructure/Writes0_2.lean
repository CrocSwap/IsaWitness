module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld2Lane.writes_ok :
    Forms.SimdStructure.Ld2Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4.writes_ok :
    Forms.SimdStructure.Ld4.data.AllProgs (·.Writes Forms.SimdStructure.Ld4.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St1.writes_ok :
    Forms.SimdStructure.St1.data.AllProgs (·.Writes Forms.SimdStructure.St1.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4Lane.writes_ok :
    Forms.SimdStructure.Ld4Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St2.writes_ok :
    Forms.SimdStructure.St2.data.AllProgs (·.Writes Forms.SimdStructure.St2.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St2Lane.writes_ok :
    Forms.SimdStructure.St2Lane.data.AllProgs
      (·.Writes Forms.SimdStructure.St2Lane.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St3LanePost.writes_ok :
    Forms.SimdStructure.St3LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.St3LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.St4.writes_ok :
    Forms.SimdStructure.St4.data.AllProgs (·.Writes Forms.SimdStructure.St4.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1.writes_ok :
    Forms.SimdStructure.Ld1.data.AllProgs (·.Writes Forms.SimdStructure.Ld1.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld2MultiplePost.writes_ok :
    Forms.SimdStructure.Ld2MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld2MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld4MultiplePost.writes_ok :
    Forms.SimdStructure.Ld4MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld4MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3Replicate.writes_ok :
    Forms.SimdStructure.Ld3Replicate.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3Replicate.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
