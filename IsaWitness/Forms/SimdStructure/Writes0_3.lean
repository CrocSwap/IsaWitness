module
public import IsaWitness.Forms.SimdStructure.Table0
public import IsaWitness.Forms.Kit.Writes.Table

/-! Write-footprint facts (`writes_ok`) of the forms in `IsaWitness.Forms.SimdStructure.Table0`
(gen_writes.py; cycle-design S3 V2). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.Std
public section

theorem Forms.SimdStructure.Ld1LanePost.writes_ok :
    Forms.SimdStructure.Ld1LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1LanePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3.writes_ok :
    Forms.SimdStructure.Ld3.data.AllProgs (·.Writes Forms.SimdStructure.Ld3.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld1MultiplePost.writes_ok :
    Forms.SimdStructure.Ld1MultiplePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld1MultiplePost.data.writes) := by
  wk_walk

theorem Forms.SimdStructure.Ld3LanePost.writes_ok :
    Forms.SimdStructure.Ld3LanePost.data.AllProgs
      (·.Writes Forms.SimdStructure.Ld3LanePost.data.writes) := by
  wk_walk

end
end IsaWitness.Forms.Impl
